#include <cuda_runtime.h>

#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>

__constant__ int c_binom[33][33];

__device__ inline int dev_get_rank(std::uint32_t mask) {
    int r = 0;
    int count = 1;
    while (mask) {
        int bit = __ffs(mask) - 1;
        r += c_binom[bit][count++];
        mask &= mask - 1;
    }
    return r;
}

__global__ void compute_layer_kernel(
    const std::uint32_t* __restrict__ d_combos,
    const std::int8_t* __restrict__ d_prev_layer,
    std::int8_t* __restrict__ d_curr_layer,
    int M,
    int prev_M
) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    int j = blockIdx.y * blockDim.y + threadIdx.y;
    if (i >= M || j >= M) return;

    std::uint32_t L = d_combos[i];
    std::uint32_t F = d_combos[j];
    if ((L & F) != 0) return;

    int best_for_leader = -127;
    for (std::uint32_t m = L & ~(L << 1); m != 0; m &= m - 1) {
        int c_lead = __ffs(m) - 1;
        std::uint32_t rem_L = L ^ (1U << c_lead);
        int r_rem_L = dev_get_rank(rem_L);

        int min_card = __ffs(F) - 1;
        std::uint32_t win_mask = (c_lead >= 31) ? 0U : (F & (~0U << (c_lead + 1)));

        int candidates[2] = {min_card, min_card};
        int num_c = 1;
        if (win_mask != 0) {
            int min_win = __ffs(win_mask) - 1;
            if (min_win != min_card) {
                candidates[num_c++] = min_win;
            }
        }

        int worst_for_leader = 127;
        for (int c_idx = 0; c_idx < num_c; ++c_idx) {
            int c_follow = candidates[c_idx];
            std::uint32_t rem_F = F ^ (1U << c_follow);
            int r_rem_F = dev_get_rank(rem_F);

            int score;
            if (c_lead > c_follow) {
                score = 1 + d_prev_layer[static_cast<std::size_t>(r_rem_L) * prev_M + r_rem_F];
            } else {
                score = -1 - d_prev_layer[static_cast<std::size_t>(r_rem_F) * prev_M + r_rem_L];
            }
            if (score < worst_for_leader) worst_for_leader = score;
        }
        if (worst_for_leader > best_for_leader) best_for_leader = worst_for_leader;
    }

    d_curr_layer[static_cast<std::size_t>(i) * M + j] = static_cast<std::int8_t>(best_for_leader);
}

__global__ void extract_deals_kernel(
    const std::uint32_t* __restrict__ d_combos_n,
    const std::int8_t* __restrict__ d_layer_n,
    int* __restrict__ d_scores,
    int M,
    std::uint32_t full_deck
) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= M) return;

    std::uint32_t L = d_combos_n[i];
    std::uint32_t F = full_deck ^ L;
    int j = dev_get_rank(F);
    d_scores[i] = d_layer_n[static_cast<std::size_t>(i) * M + j];
}

static std::vector<std::uint32_t> get_host_combinations(int n_cards, int k) {
    std::vector<std::uint32_t> result;
    if (k == 0) {
        result.push_back(0);
        return result;
    }
    std::uint32_t mask = (1U << k) - 1U;
    const std::uint32_t limit = 1U << n_cards;
    while (mask < limit) {
        result.push_back(mask);
        std::uint32_t c = mask & (~mask + 1U);
        std::uint32_t r = mask + c;
        mask = (((r ^ mask) >> 2) / c) | r;
    }
    return result;
}

static long long my_gcd(long long a, long long b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) {
        long long t = b;
        b = a % b;
        a = t;
    }
    return a ? a : 1;
}

int main() {
    cudaDeviceProp prop{};
    cudaGetDeviceProperties(&prop, 0);
    std::printf("=== Stage 2: Bottom-up 2D table (CUDA GPU: %s, %.2f GiB VRAM) ===\n",
                prop.name, static_cast<double>(prop.totalGlobalMem) / (1024.0 * 1024.0 * 1024.0));

    int h_binom[33][33]{};
    for (int i = 0; i <= 32; ++i) {
        h_binom[i][0] = 1;
        for (int j = 1; j <= i; ++j) {
            h_binom[i][j] = h_binom[i - 1][j - 1] + h_binom[i - 1][j];
        }
    }
    cudaMemcpyToSymbol(c_binom, h_binom, sizeof(h_binom));

    for (int n = 1; n <= 12; ++n) {
        const int num_cards = 2 * n;
        auto t0 = std::chrono::high_resolution_clock::now();

        std::int8_t* d_prev = nullptr;
        std::int8_t* d_curr = nullptr;
        cudaMalloc(&d_prev, 1);
        cudaMemset(d_prev, 0, 1);
        int prev_M = 1;
        std::size_t prev_bytes = 1;
        std::size_t peak_two_layer_bytes = 1;
        bool oom = false;

        for (int k = 1; k <= n; ++k) {
            auto h_combos = get_host_combinations(num_cards, k);
            int M = static_cast<int>(h_combos.size());
            std::size_t layer_bytes = static_cast<std::size_t>(M) * M * sizeof(std::int8_t);

            std::size_t free_b = 0, total_b = 0;
            cudaMemGetInfo(&free_b, &total_b);
            if (layer_bytes + M * sizeof(std::uint32_t) > free_b) {
                std::printf("n = %2d, k = %2d: OOM! Required %.1f MiB (+ prev %.1f MiB = %.1f MiB), free GPU VRAM = %.1f MiB.\n",
                            n, k,
                            static_cast<double>(layer_bytes) / (1024.0 * 1024.0),
                            static_cast<double>(prev_bytes) / (1024.0 * 1024.0),
                            static_cast<double>(prev_bytes + layer_bytes) / (1024.0 * 1024.0),
                            static_cast<double>(free_b) / (1024.0 * 1024.0));
                cudaFree(d_prev);
                oom = true;
                break;
            }

            std::uint32_t* d_combos = nullptr;
            if (cudaMalloc(&d_combos, M * sizeof(std::uint32_t)) != cudaSuccess ||
                cudaMalloc(&d_curr, layer_bytes) != cudaSuccess) {
                std::printf("n = %2d, k = %2d: cudaMalloc failed (two-layer = %.1f MiB).\n",
                            n, k, static_cast<double>(prev_bytes + layer_bytes) / (1024.0 * 1024.0));
                if (d_combos) cudaFree(d_combos);
                cudaFree(d_prev);
                oom = true;
                break;
            }

            peak_two_layer_bytes = std::max(peak_two_layer_bytes, prev_bytes + layer_bytes);
            cudaMemcpy(d_combos, h_combos.data(), M * sizeof(std::uint32_t), cudaMemcpyHostToDevice);

            dim3 block(16, 16);
            dim3 grid((M + block.x - 1) / block.x, (M + block.y - 1) / block.y);
            compute_layer_kernel<<<grid, block>>>(d_combos, d_prev, d_curr, M, prev_M);
            cudaError_t err = cudaDeviceSynchronize();
            if (err != cudaSuccess) {
                std::printf("n = %2d, k = %2d: kernel error: %s\n", n, k, cudaGetErrorString(err));
                cudaFree(d_combos);
                cudaFree(d_curr);
                cudaFree(d_prev);
                oom = true;
                break;
            }

            cudaFree(d_prev);
            cudaFree(d_combos);
            d_prev = d_curr;
            prev_M = M;
            prev_bytes = layer_bytes;
        }

        if (oom) break;

        auto h_combos_n = get_host_combinations(num_cards, n);
        int M = static_cast<int>(h_combos_n.size());
        const std::uint32_t full_deck = (1U << num_cards) - 1U;

        std::uint32_t* d_combos_n = nullptr;
        int* d_scores = nullptr;
        cudaMalloc(&d_combos_n, M * sizeof(std::uint32_t));
        cudaMemcpy(d_combos_n, h_combos_n.data(), M * sizeof(std::uint32_t), cudaMemcpyHostToDevice);
        cudaMalloc(&d_scores, M * sizeof(int));

        int threads = 256;
        int blocks = (M + threads - 1) / threads;
        extract_deals_kernel<<<blocks, threads>>>(d_combos_n, d_prev, d_scores, M, full_deck);
        cudaDeviceSynchronize();

        std::vector<int> h_scores(M);
        cudaMemcpy(h_scores.data(), d_scores, M * sizeof(int), cudaMemcpyDeviceToHost);

        cudaFree(d_prev);
        cudaFree(d_combos_n);
        cudaFree(d_scores);

        long long total_score = 0;
        for (int i = 0; i < M; ++i) total_score += h_scores[i];

        auto t1 = std::chrono::high_resolution_clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        long long g = my_gcd(total_score, static_cast<long long>(M));
        double peak_mib = static_cast<double>(peak_two_layer_bytes) / (1024.0 * 1024.0);

        std::printf("n = %2d | deals = %8d | sum = %9lld | avg = %9.6f (%lld/%lld) | Peak2Layer = %9.1f MiB | time = %8.2f ms\n",
                    n, M, total_score, static_cast<double>(total_score) / M,
                    total_score / g, static_cast<long long>(M) / g, peak_mib, ms);
        std::fflush(stdout);
    }
    return 0;
}
