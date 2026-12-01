#include <cuda_runtime.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <thread>
#include <vector>

#define CHECK_CUDA(call)                                                       \
    do {                                                                       \
        cudaError_t err = call;                                                \
        if (err != cudaSuccess) {                                              \
            std::cerr << "CUDA Error: " << cudaGetErrorString(err) << " at "   \
                      << __FILE__ << ":" << __LINE__ << std::endl;             \
            std::exit(1);                                                      \
        }                                                                      \
    } while (0)

constexpr int MAX_GPUS = 16;

struct ShardPtrs {
    const uint8_t* ptrs[MAX_GPUS];
};

__constant__ uint64_t d_binom[52][52];

// 48-bit O(1) Combinadic Rank using four 12-bit chunks (supports up to 2k = 48 -> n = 24)
template <bool NEED_LUT3>
__device__ __forceinline__ uint64_t get_rank_mask_dev(
    uint64_t mask,
    const uint32_t* __restrict__ s_lut0,
    const uint32_t* __restrict__ g_lut1,
    const uint64_t* __restrict__ g_lut2,
    const uint64_t* __restrict__ g_lut3)
{
    uint32_t m0 = static_cast<uint32_t>(mask) & 0xFFFU;
    uint32_t m1 = static_cast<uint32_t>(mask >> 12) & 0xFFFU;
    uint32_t m2 = static_cast<uint32_t>(mask >> 24) & 0xFFFU;
    int p0 = __popc(m0);
    int p01 = p0 + __popc(m1);
    uint64_t r = static_cast<uint64_t>(s_lut0[m0]) +
                 static_cast<uint64_t>(g_lut1[p0 * 4096 + m1]) +
                 g_lut2[p01 * 4096 + m2];
    if constexpr (NEED_LUT3) {
        uint32_t m3 = static_cast<uint32_t>(mask >> 36) & 0xFFFU;
        int p012 = p01 + __popc(m2);
        r += g_lut3[p012 * 4096 + m3];
    }
    return r;
}

// Read 4-bit nibble-packed w_sub (tricks won by leader at layer k_prev = k - 1)
template <bool SINGLE_SHARD>
__device__ __forceinline__ int read_w_sub_dev(
    uint64_t rem_mask,
    uint64_t r_sub,
    int k_prev,
    const ShardPtrs& prev_shards,
    uint64_t gpu_mask,
    int gpu_shift)
{
    uint64_t byte_idx = r_sub >> 1;
    uint8_t packed;
    if constexpr (SINGLE_SHARD) {
        packed = __ldg(&prev_shards.ptrs[0][byte_idx]);
    } else {
        uint64_t page = byte_idx >> 12;
        int shard_id = static_cast<int>(page & gpu_mask);
        uint64_t local_byte = ((page >> gpu_shift) << 12) | (byte_idx & 0xFFFULL);
        packed = __ldg(&prev_shards.ptrs[shard_id][local_byte]);
    }
    int delta = (packed >> ((r_sub & 1ULL) << 2)) & 0xF;
    int h_sub = __popcll(rem_mask >> k_prev);
    return h_sub + delta - 8;
}

__device__ __forceinline__ uint64_t unrank_mask_dev(uint64_t idx, int n_cards, int k) {
    uint64_t mask = 0;
    int rem_k = k;
    for (int b = n_cards - 1; b >= 0 && rem_k > 0; --b) {
        uint64_t c = d_binom[b][rem_k];
        if (idx >= c) {
            idx -= c;
            mask |= (1ULL << b);
            --rem_k;
        }
    }
    return mask;
}

__device__ __forceinline__ uint64_t remove_two_bits_dev(uint64_t m, int c1, int c2) {
    uint64_t mask2 = (1ULL << c2) - 1ULL;
    uint64_t m1 = (m & mask2) | ((m >> 1) & ~mask2);
    uint64_t mask1 = (1ULL << c1) - 1ULL;
    return (m1 & mask1) | ((m1 >> 1) & ~mask1);
}

// 4 blocks of (256 threads * 8 items = 2,048 states) = 8,192 states = 4,096 bytes (1 exact 4KB page!)
template <bool IS_FINAL, bool SINGLE_SHARD, bool NEED_LUT3, int BLOCK_SIZE = 256, int ITEMS_PER_THREAD = 8>
__global__ void solve_canonical_nibble_kernel(
    int k,
    uint64_t M,
    int gpu_id,
    uint64_t gpu_mask,
    int gpu_shift,
    uint64_t local_block_offset,
    ShardPtrs prev_shards,
    uint8_t* __restrict__ local_curr_shard,
    const uint32_t* __restrict__ g_lut0,
    const uint32_t* __restrict__ g_lut1,
    const uint64_t* __restrict__ g_lut2,
    const uint64_t* __restrict__ g_lut3,
    long long* __restrict__ d_total_sum)
{
    __shared__ uint32_t s_lut0[4096];
    for (int i = threadIdx.x; i < 4096; i += BLOCK_SIZE) {
        s_lut0[i] = g_lut0[i];
    }
    __syncthreads();

    // 4 blocks = 1 4KB page (8,192 states)
    const uint64_t local_blk = local_block_offset + blockIdx.x;
    const uint64_t local_page = local_blk >> 2;
    const uint64_t sub_page = local_blk & 3ULL;
    const uint64_t global_page = (local_page << gpu_shift) | static_cast<uint64_t>(gpu_id);
    const uint64_t global_blk = (global_page << 2) | sub_page;

    const uint64_t start_idx = global_blk * (BLOCK_SIZE * ITEMS_PER_THREAD) +
                               static_cast<uint64_t>(threadIdx.x) * ITEMS_PER_THREAD;

    const int num_cards = 2 * k;
    const int k_prev = k - 1;
    const uint64_t full_deck = (1ULL << num_cards) - 1ULL;
    const uint64_t sub_full_deck = (1ULL << (num_cards - 2)) - 1ULL;

    long long thread_sum = 0;

    if (start_idx < M) {
        const uint64_t end_idx = min(M, start_idx + ITEMS_PER_THREAD);
        uint64_t L = unrank_mask_dev(start_idx, num_cards, k);

        uint8_t* out_ptr = nullptr;
        if constexpr (!IS_FINAL) {
            const uint64_t local_byte_base =
                static_cast<uint64_t>(blockIdx.x) * 1024ULL +
                static_cast<uint64_t>(threadIdx.x) * (ITEMS_PER_THREAD / 2);
            out_ptr = local_curr_shard + local_byte_base;
        }

        for (uint64_t idx = start_idx; idx < end_idx; idx += 2) {
            uint8_t packed_byte = 0;

            #pragma unroll 2
            for (int pair_i = 0; pair_i < 2; ++pair_i) {
                const uint64_t F = full_deck ^ L;
                int best_w = -1;
                const int min_card = __ffsll(F) - 1;

                for (uint64_t m = L & ~(L << 1); m != 0; m &= m - 1ULL) {
                    const int c_lead = __ffsll(m) - 1;
                    const uint64_t win_mask = F & (~0ULL << (c_lead + 1));

                    int worst_w;
                    // Candidate 1: min_card
                    {
                        const int c_follow = min_card;
                        const int c1 = (c_lead < c_follow) ? c_lead : c_follow;
                        const int c2 = (c_lead < c_follow) ? c_follow : c_lead;
                        const uint64_t rem_L = remove_two_bits_dev(L, c1, c2);

                        if (c_lead > c_follow) {
                            uint64_t r_sub = get_rank_mask_dev<NEED_LUT3>(rem_L, s_lut0, g_lut1, g_lut2, g_lut3);
                            int w_sub = read_w_sub_dev<SINGLE_SHARD>(rem_L, r_sub, k_prev, prev_shards, gpu_mask, gpu_shift);
                            worst_w = 1 + w_sub;
                        } else {
                            const uint64_t rem_F = sub_full_deck ^ rem_L;
                            uint64_t r_sub = get_rank_mask_dev<NEED_LUT3>(rem_F, s_lut0, g_lut1, g_lut2, g_lut3);
                            int w_sub = read_w_sub_dev<SINGLE_SHARD>(rem_F, r_sub, k_prev, prev_shards, gpu_mask, gpu_shift);
                            worst_w = k_prev - w_sub;
                        }
                    }

                    // Candidate 2: min_win
                    if (win_mask != 0) {
                        const int min_win = __ffsll(win_mask) - 1;
                        if (min_win != min_card) {
                            const uint64_t rem_L = remove_two_bits_dev(L, c_lead, min_win);
                            const uint64_t rem_F = sub_full_deck ^ rem_L;
                            uint64_t r_sub = get_rank_mask_dev<NEED_LUT3>(rem_F, s_lut0, g_lut1, g_lut2, g_lut3);
                            int w_sub = read_w_sub_dev<SINGLE_SHARD>(rem_F, r_sub, k_prev, prev_shards, gpu_mask, gpu_shift);
                            int cand_w = k_prev - w_sub;
                            worst_w = min(worst_w, cand_w);
                        }
                    }

                    best_w = max(best_w, worst_w);
                }

                thread_sum += (2 * best_w - k);

                if constexpr (!IS_FINAL) {
                    int h = __popcll(L >> k);
                    uint8_t nibble = static_cast<uint8_t>((best_w - h + 8) & 0xF);
                    packed_byte |= (nibble << (pair_i * 4));
                }

                // Advance L via Gosper's hack
                uint64_t c = L & (~L + 1ULL);
                uint64_t r = L + c;
                L = (((r ^ L) >> 2) / c) | r;
            }

            if constexpr (!IS_FINAL) {
                *out_ptr++ = packed_byte;
            }
        }
    }

    // Block-level reduction for total_sum
    for (int offset = 16; offset > 0; offset /= 2) {
        thread_sum += __shfl_down_sync(0xffffffff, thread_sum, offset);
    }
    __shared__ long long warp_sums[BLOCK_SIZE / 32];
    if ((threadIdx.x & 31) == 0) {
        warp_sums[threadIdx.x >> 5] = thread_sum;
    }
    __syncthreads();
    if (threadIdx.x < (BLOCK_SIZE / 32)) {
        long long block_sum = warp_sums[threadIdx.x];
        for (int offset = (BLOCK_SIZE / 64); offset > 0; offset /= 2) {
            block_sum += __shfl_down_sync(0xff, block_sum, offset);
        }
        if (threadIdx.x == 0 && block_sum != 0) {
            atomicAdd(reinterpret_cast<unsigned long long*>(d_total_sum),
                      static_cast<unsigned long long>(block_sum));
        }
    }
}

long long my_gcd(long long a, long long b) {
    a = std::abs(a);
    b = std::abs(b);
    while (b) {
        a %= b;
        std::swap(a, b);
    }
    return a;
}

class MultiGPUCanonicalSolver {
    uint64_t h_binom_[52][52];
    int num_gpus_ = 1;
    int gpu_shift_ = 0;
    uint64_t gpu_mask_ = 0;

    uint32_t* d_lut0_[MAX_GPUS] = {nullptr};
    uint32_t* d_lut1_[MAX_GPUS] = {nullptr};
    uint64_t* d_lut2_[MAX_GPUS] = {nullptr};
    uint64_t* d_lut3_[MAX_GPUS] = {nullptr};
    long long* d_sum_[MAX_GPUS] = {nullptr};

    void launch_kernel(
        bool is_final,
        bool single_shard,
        bool need_lut3,
        uint64_t num_blocks,
        int k,
        uint64_t M,
        int g,
        uint64_t local_block_offset,
        ShardPtrs prev_ptrs,
        uint8_t* d_curr)
    {
        const unsigned int grid = static_cast<unsigned int>(num_blocks);
        if (is_final) {
            if (single_shard) {
                if (need_lut3)
                    solve_canonical_nibble_kernel<true, true, true><<<grid, 256>>>(k, M, g, gpu_mask_, gpu_shift_, local_block_offset, prev_ptrs, nullptr, d_lut0_[g], d_lut1_[g], d_lut2_[g], d_lut3_[g], d_sum_[g]);
                else
                    solve_canonical_nibble_kernel<true, true, false><<<grid, 256>>>(k, M, g, gpu_mask_, gpu_shift_, local_block_offset, prev_ptrs, nullptr, d_lut0_[g], d_lut1_[g], d_lut2_[g], d_lut3_[g], d_sum_[g]);
            } else {
                if (need_lut3)
                    solve_canonical_nibble_kernel<true, false, true><<<grid, 256>>>(k, M, g, gpu_mask_, gpu_shift_, local_block_offset, prev_ptrs, nullptr, d_lut0_[g], d_lut1_[g], d_lut2_[g], d_lut3_[g], d_sum_[g]);
                else
                    solve_canonical_nibble_kernel<true, false, false><<<grid, 256>>>(k, M, g, gpu_mask_, gpu_shift_, local_block_offset, prev_ptrs, nullptr, d_lut0_[g], d_lut1_[g], d_lut2_[g], d_lut3_[g], d_sum_[g]);
            }
        } else {
            if (single_shard) {
                if (need_lut3)
                    solve_canonical_nibble_kernel<false, true, true><<<grid, 256>>>(k, M, g, gpu_mask_, gpu_shift_, local_block_offset, prev_ptrs, d_curr, d_lut0_[g], d_lut1_[g], d_lut2_[g], d_lut3_[g], d_sum_[g]);
                else
                    solve_canonical_nibble_kernel<false, true, false><<<grid, 256>>>(k, M, g, gpu_mask_, gpu_shift_, local_block_offset, prev_ptrs, d_curr, d_lut0_[g], d_lut1_[g], d_lut2_[g], d_lut3_[g], d_sum_[g]);
            } else {
                if (need_lut3)
                    solve_canonical_nibble_kernel<false, false, true><<<grid, 256>>>(k, M, g, gpu_mask_, gpu_shift_, local_block_offset, prev_ptrs, d_curr, d_lut0_[g], d_lut1_[g], d_lut2_[g], d_lut3_[g], d_sum_[g]);
                else
                    solve_canonical_nibble_kernel<false, false, false><<<grid, 256>>>(k, M, g, gpu_mask_, gpu_shift_, local_block_offset, prev_ptrs, d_curr, d_lut0_[g], d_lut1_[g], d_lut2_[g], d_lut3_[g], d_sum_[g]);
            }
        }
    }

    void init_tables() {
        for (int i = 0; i < 52; ++i) {
            h_binom_[i][0] = 1;
            for (int j = 1; j <= i; ++j) {
                h_binom_[i][j] = h_binom_[i - 1][j - 1] + h_binom_[i - 1][j];
            }
            for (int j = i + 1; j < 52; ++j) {
                h_binom_[i][j] = 0;
            }
        }

        int raw_gpus = 0;
        CHECK_CUDA(cudaGetDeviceCount(&raw_gpus));
        num_gpus_ = 1;
        gpu_shift_ = 0;
        while ((num_gpus_ * 2) <= raw_gpus && (num_gpus_ * 2) <= MAX_GPUS) {
            num_gpus_ *= 2;
            gpu_shift_++;
        }
        gpu_mask_ = static_cast<uint64_t>(num_gpus_ - 1);

        cudaDeviceProp prop;
        CHECK_CUDA(cudaGetDeviceProperties(&prop, 0));
        size_t free_b = 0, total_b = 0;
        CHECK_CUDA(cudaMemGetInfo(&free_b, &total_b));
        std::cout << "Detected " << num_gpus_ << "x " << prop.name
                  << " (" << (total_b / (1024 * 1024)) << " MB VRAM/GPU)\n";

        if (num_gpus_ > 1) {
            for (int i = 0; i < num_gpus_; ++i) {
                CHECK_CUDA(cudaSetDevice(i));
                for (int j = 0; j < num_gpus_; ++j) {
                    if (i != j) {
                        int can_access = 0;
                        CHECK_CUDA(cudaDeviceCanAccessPeer(&can_access, i, j));
                        if (can_access) {
                            cudaDeviceEnablePeerAccess(j, 0);
                        }
                    }
                }
            }
        }

        std::vector<uint32_t> h_lut0(4096);
        std::vector<uint32_t> h_lut1(13 * 4096);
        std::vector<uint64_t> h_lut2(25 * 4096);
        std::vector<uint64_t> h_lut3(25 * 4096);

        auto ctz = [](uint32_t x) {
            int c = 0;
            while ((x & 1U) == 0) { x >>= 1; ++c; }
            return c;
        };

        for (int m = 0; m < 4096; ++m) {
            {
                uint32_t r = 0;
                int c = 1;
                uint32_t tmp = m;
                while (tmp) {
                    int b = ctz(tmp);
                    r += static_cast<uint32_t>(h_binom_[b][c++]);
                    tmp &= tmp - 1;
                }
                h_lut0[m] = r;
            }
            for (int p0 = 0; p0 <= 12; ++p0) {
                uint32_t r = 0;
                int c = p0 + 1;
                uint32_t tmp = m;
                while (tmp) {
                    int b = ctz(tmp);
                    r += static_cast<uint32_t>(h_binom_[b + 12][c++]);
                    tmp &= tmp - 1;
                }
                h_lut1[p0 * 4096 + m] = r;
            }
            for (int p01 = 0; p01 < 25; ++p01) {
                uint64_t r2 = 0, r3 = 0;
                int c2 = p01 + 1, c3 = p01 + 1;
                uint32_t tmp = m;
                while (tmp) {
                    int b = ctz(tmp);
                    r2 += h_binom_[b + 24][c2++];
                    r3 += h_binom_[b + 36][c3++];
                    tmp &= tmp - 1;
                }
                h_lut2[p01 * 4096 + m] = r2;
                h_lut3[p01 * 4096 + m] = r3;
            }
        }

        for (int g = 0; g < num_gpus_; ++g) {
            CHECK_CUDA(cudaSetDevice(g));
            CHECK_CUDA(cudaMemcpyToSymbol(d_binom, h_binom_, sizeof(h_binom_)));
            CHECK_CUDA(cudaMalloc(&d_lut0_[g], h_lut0.size() * sizeof(uint32_t)));
            CHECK_CUDA(cudaMalloc(&d_lut1_[g], h_lut1.size() * sizeof(uint32_t)));
            CHECK_CUDA(cudaMalloc(&d_lut2_[g], h_lut2.size() * sizeof(uint64_t)));
            CHECK_CUDA(cudaMalloc(&d_lut3_[g], h_lut3.size() * sizeof(uint64_t)));
            CHECK_CUDA(cudaMalloc(&d_sum_[g], sizeof(long long)));

            CHECK_CUDA(cudaMemcpy(d_lut0_[g], h_lut0.data(), h_lut0.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
            CHECK_CUDA(cudaMemcpy(d_lut1_[g], h_lut1.data(), h_lut1.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
            CHECK_CUDA(cudaMemcpy(d_lut2_[g], h_lut2.data(), h_lut2.size() * sizeof(uint64_t), cudaMemcpyHostToDevice));
            CHECK_CUDA(cudaMemcpy(d_lut3_[g], h_lut3.data(), h_lut3.size() * sizeof(uint64_t), cudaMemcpyHostToDevice));
        }
    }

public:
    MultiGPUCanonicalSolver() {
        init_tables();
    }

    ~MultiGPUCanonicalSolver() {
        for (int g = 0; g < num_gpus_; ++g) {
            cudaSetDevice(g);
            cudaFree(d_lut0_[g]);
            cudaFree(d_lut1_[g]);
            cudaFree(d_lut2_[g]);
            cudaFree(d_lut3_[g]);
            cudaFree(d_sum_[g]);
        }
    }

    void solve_up_to(int max_n) {
        auto t_start = std::chrono::high_resolution_clock::now();

        uint8_t* d_prev_shards[MAX_GPUS] = {nullptr};
        size_t prev_shard_bytes = 4096;
        for (int g = 0; g < num_gpus_; ++g) {
            CHECK_CUDA(cudaSetDevice(g));
            CHECK_CUDA(cudaMalloc(&d_prev_shards[g], prev_shard_bytes));
            CHECK_CUDA(cudaMemset(d_prev_shards[g], 0x88, prev_shard_bytes));
        }

        const bool single_shard = (num_gpus_ == 1);

        for (int k = 1; k <= max_n; ++k) {
            auto t0 = std::chrono::high_resolution_clock::now();
            const uint64_t M = h_binom_[2 * k][k];
            const bool is_final = (k == max_n);
            const bool need_lut3 = ((k - 1) >= 19);

            // 1 page = 8,192 states = 4,096 bytes = 4 blocks of 2,048 states
            const uint64_t total_pages = (M + 8191ULL) / 8192ULL;
            const uint64_t pages_per_gpu = (total_pages + num_gpus_ - 1) / num_gpus_;
            const uint64_t blocks_per_gpu = pages_per_gpu * 4ULL;
            const size_t curr_shard_bytes = is_final ? 0 : (pages_per_gpu * 4096ULL);

            CHECK_CUDA(cudaSetDevice(0));
            size_t free_vram = 0, total_vram = 0;
            CHECK_CUDA(cudaMemGetInfo(&free_vram, &total_vram));

            const bool use_host_staging = (!is_final) && (curr_shard_bytes + (256ULL << 20) > free_vram);

            uint8_t* d_curr_shards[MAX_GPUS] = {nullptr};
            std::vector<std::vector<uint8_t>> h_staged_shards;

            ShardPtrs prev_ptrs;
            for (int g = 0; g < num_gpus_; ++g) {
                prev_ptrs.ptrs[g] = d_prev_shards[g];
                CHECK_CUDA(cudaSetDevice(g));
                CHECK_CUDA(cudaMemset(d_sum_[g], 0, sizeof(long long)));
            }

            if (!use_host_staging) {
                if (!is_final) {
                    for (int g = 0; g < num_gpus_; ++g) {
                        CHECK_CUDA(cudaSetDevice(g));
                        CHECK_CUDA(cudaMalloc(&d_curr_shards[g], curr_shard_bytes));
                    }
                }

                for (int g = 0; g < num_gpus_; ++g) {
                    CHECK_CUDA(cudaSetDevice(g));
                    launch_kernel(is_final, single_shard, need_lut3, blocks_per_gpu,
                                  k, M, g, 0, prev_ptrs, d_curr_shards[g]);
                }
                for (int g = 0; g < num_gpus_; ++g) {
                    CHECK_CUDA(cudaSetDevice(g));
                    CHECK_CUDA(cudaDeviceSynchronize());
                }
            } else {
                // Tier 3 (2TB DDR5 Host RAM Staging): Process in 1GB GPU chunks in parallel across all GPUs
                h_staged_shards.resize(num_gpus_);
                const uint64_t chunk_pages = std::min<uint64_t>(pages_per_gpu, 262144ULL); // 1 GB per GPU chunk

                std::vector<std::thread> alloc_threads;
                for (int g = 0; g < num_gpus_; ++g) {
                    alloc_threads.emplace_back([&, g]() {
                        h_staged_shards[g].resize(curr_shard_bytes);
                        CHECK_CUDA(cudaSetDevice(g));
                        CHECK_CUDA(cudaMalloc(&d_curr_shards[g], chunk_pages * 4096ULL));
                    });
                }
                for (auto& th : alloc_threads) th.join();

                for (uint64_t page_off = 0; page_off < pages_per_gpu; page_off += chunk_pages) {
                    const uint64_t cur_pages = std::min<uint64_t>(chunk_pages, pages_per_gpu - page_off);
                    const uint64_t cur_blocks = cur_pages * 4ULL;
                    const uint64_t blk_off = page_off * 4ULL;

                    for (int g = 0; g < num_gpus_; ++g) {
                        CHECK_CUDA(cudaSetDevice(g));
                        launch_kernel(false, single_shard, need_lut3, cur_blocks,
                                      k, M, g, blk_off, prev_ptrs, d_curr_shards[g]);
                    }

                    std::vector<std::thread> copy_threads;
                    for (int g = 0; g < num_gpus_; ++g) {
                        copy_threads.emplace_back([&, g]() {
                            CHECK_CUDA(cudaSetDevice(g));
                            CHECK_CUDA(cudaDeviceSynchronize());
                            CHECK_CUDA(cudaMemcpy(
                                h_staged_shards[g].data() + page_off * 4096ULL,
                                d_curr_shards[g],
                                cur_pages * 4096ULL,
                                cudaMemcpyDeviceToHost));
                        });
                    }
                    for (auto& th : copy_threads) th.join();
                }

                for (int g = 0; g < num_gpus_; ++g) {
                    CHECK_CUDA(cudaSetDevice(g));
                    CHECK_CUDA(cudaFree(d_curr_shards[g]));
                    d_curr_shards[g] = nullptr;
                }
            }

            long long total_score = 0;
            for (int g = 0; g < num_gpus_; ++g) {
                CHECK_CUDA(cudaSetDevice(g));
                long long gpu_sum = 0;
                CHECK_CUDA(cudaMemcpy(&gpu_sum, d_sum_[g], sizeof(long long), cudaMemcpyDeviceToHost));
                total_score += gpu_sum;
                CHECK_CUDA(cudaFree(d_prev_shards[g]));
                d_prev_shards[g] = nullptr;
            }

            if (use_host_staging) {
                std::vector<std::thread> reload_threads;
                for (int g = 0; g < num_gpus_; ++g) {
                    reload_threads.emplace_back([&, g]() {
                        CHECK_CUDA(cudaSetDevice(g));
                        CHECK_CUDA(cudaMalloc(&d_prev_shards[g], curr_shard_bytes));
                        CHECK_CUDA(cudaMemcpy(d_prev_shards[g], h_staged_shards[g].data(), curr_shard_bytes, cudaMemcpyHostToDevice));
                        std::vector<uint8_t>().swap(h_staged_shards[g]);
                    });
                }
                for (auto& th : reload_threads) th.join();
            } else {
                for (int g = 0; g < num_gpus_; ++g) {
                    d_prev_shards[g] = d_curr_shards[g];
                }
            }

            auto t1 = std::chrono::high_resolution_clock::now();
            double step_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
            double total_ms = std::chrono::duration<double, std::milli>(t1 - t_start).count();

            double avg = static_cast<double>(total_score) / M;
            long long g_div = my_gcd(total_score, static_cast<long long>(M));
            double mem_mb = static_cast<double>((prev_shard_bytes + curr_shard_bytes) * num_gpus_) / (1024.0 * 1024.0);

            std::cout << "n = " << std::setw(2) << k << ": "
                      << std::setw(14) << M << " deals | sum = "
                      << std::setw(15) << total_score << " | avg = "
                      << std::fixed << std::setprecision(6) << std::setw(9) << avg
                      << " (" << (total_score / g_div) << "/" << (static_cast<long long>(M) / g_div) << ")"
                      << " | Mem = " << std::setprecision(2) << std::setw(8) << mem_mb << " MB"
                      << (use_host_staging ? " [DDR5-Staged]" : "")
                      << " | step = " << std::setprecision(1) << std::setw(7) << step_ms << " ms"
                      << " | cum = " << std::setw(7) << total_ms << " ms\n";

            prev_shard_bytes = curr_shard_bytes;
        }

        for (int g = 0; g < num_gpus_; ++g) {
            if (d_prev_shards[g]) {
                CHECK_CUDA(cudaSetDevice(g));
                CHECK_CUDA(cudaFree(d_prev_shards[g]));
            }
        }
    }
};

int main(int argc, char** argv) {
    int max_n = (argc > 1) ? std::atoi(argv[1]) : 19;
    std::cout << "=== 4-Bit Nibble-Packed Multi-GPU Canonical DP Solver (max_n = " << max_n << ") ===\n";
    MultiGPUCanonicalSolver solver;
    solver.solve_up_to(max_n);
    return 0;
}
