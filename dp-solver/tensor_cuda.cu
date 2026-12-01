#include <cuda_runtime.h>
#include <device_launch_parameters.h>

#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <numeric>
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
    const int8_t* __restrict__ d_prev_layer,
    int8_t* __restrict__ d_curr_layer,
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
        std::uint32_t win_mask = (c_lead >= 31) ? 0 : (F & (~0U << (c_lead + 1)));

        int candidates[2];
        candidates[0] = min_card;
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
                score = 1 + d_prev_layer[static_cast<size_t>(r_rem_L) * prev_M + r_rem_F];
            } else {
                score = -1 - d_prev_layer[static_cast<size_t>(r_rem_F) * prev_M + r_rem_L];
            }
            if (score < worst_for_leader) worst_for_leader = score;
        }

        if (worst_for_leader > best_for_leader) best_for_leader = worst_for_leader;
    }

    d_curr_layer[static_cast<size_t>(i) * M + j] = static_cast<int8_t>(best_for_leader);
}

__global__ void extract_deals_kernel(
    const std::uint32_t* __restrict__ d_combos_n,
    const int8_t* __restrict__ d_layer_n,
    int* __restrict__ d_scores,
    int M,
    std::uint32_t full_deck
) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= M) return;

    std::uint32_t L = d_combos_n[i];
    std::uint32_t F = full_deck ^ L;
    int j = dev_get_rank(F);
    d_scores[i] = d_layer_n[static_cast<size_t>(i) * M + j];
}

// Host helper to compute combinations
std::vector<std::uint32_t> get_host_combinations(int n_cards, int k) {
    std::vector<std::uint32_t> result;
    if (k == 0) {
        result.push_back(0);
        return result;
    }
    std::uint32_t mask = (1U << k) - 1;
    const std::uint32_t limit = 1U << n_cards;
    while (mask < limit) {
        result.push_back(mask);
        std::uint32_t c = mask & -mask;
        std::uint32_t r = mask + c;
        mask = (((r ^ mask) >> 2) / c) | r;
    }
    return result;
}

int host_get_rank(std::uint32_t mask, const int binom[33][33]) {
    int r = 0;
    int count = 1;
    while (mask) {
        int bit = std::countr_zero(mask);
        r += binom[bit][count++];
        mask &= mask - 1;
    }
    return r;
}

static long long my_gcd(long long a, long long b) {
    while (b) {
        long long t = b;
        b = a % b;
        a = t;
    }
    return a;
}

int main() {
    int h_binom[33][33];
    for (int i = 0; i <= 32; ++i) {
        h_binom[i][0] = 1;
        for (int j = 1; j <= i; ++j) {
            h_binom[i][j] = h_binom[i - 1][j - 1] + h_binom[i - 1][j];
        }
        for (int j = i + 1; j <= 32; ++j) {
            h_binom[i][j] = 0;
        }
    }
    cudaMemcpyToSymbol(c_binom, h_binom, sizeof(h_binom));

    printf("=== Dense Bottom-Up Tensor DP on CUDA (RTX 3070) ===\n");

    for (int n = 1; n <= 9; ++n) {
        const int num_cards = 2 * n;
        auto t0 = std::chrono::high_resolution_clock::now();

        // Layer 0 is just 1 byte on device with value 0
        int8_t* d_prev = nullptr;
        int8_t* d_curr = nullptr;
        cudaMalloc(&d_prev, 1);
        cudaMemset(d_prev, 0, 1);
        int prev_M = 1;

        for (int k = 1; k <= n; ++k) {
            auto h_combos = get_host_combinations(num_cards, k);
            int M = static_cast<int>(h_combos.size());
            size_t layer_bytes = static_cast<size_t>(M) * M * sizeof(int8_t);

            std::uint32_t* d_combos = nullptr;
            cudaMalloc(&d_combos, M * sizeof(std::uint32_t));
            cudaMemcpy(d_combos, h_combos.data(), M * sizeof(std::uint32_t), cudaMemcpyHostToDevice);

            cudaMalloc(&d_curr, layer_bytes);

            dim3 block(16, 16);
            dim3 grid((M + block.x - 1) / block.x, (M + block.y - 1) / block.y);

            compute_layer_kernel<<<grid, block>>>(d_combos, d_prev, d_curr, M, prev_M);
            cudaDeviceSynchronize();

            cudaFree(d_prev);
            cudaFree(d_combos);

            d_prev = d_curr;
            prev_M = M;
        }

        // Layer n is complete. Extract scores on GPU and copy only M scores back
        auto h_combos_n = get_host_combinations(num_cards, n);
        int M = static_cast<int>(h_combos_n.size());
        const std::uint32_t full_deck = (1U << num_cards) - 1;

        std::uint32_t* d_combos_n = nullptr;
        cudaMalloc(&d_combos_n, M * sizeof(std::uint32_t));
        cudaMemcpy(d_combos_n, h_combos_n.data(), M * sizeof(std::uint32_t), cudaMemcpyHostToDevice);

        int* d_scores = nullptr;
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
        for (int i = 0; i < M; ++i) {
            total_score += h_scores[i];
        }

        auto t1 = std::chrono::high_resolution_clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        double avg = static_cast<double>(total_score) / M;
        long long g = my_gcd(std::abs(total_score), static_cast<long long>(M));

        printf("n = %d: %5d deals, sum = %5lld, avg = %9.6f (%lld/%lld), time = %7.2f ms\n",
               n, M, total_score, avg, total_score / g, M / g, ms);
    }

    return 0;
}
