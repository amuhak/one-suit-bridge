#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <numeric>
#include <print>
#include <vector>
#include <immintrin.h>

class FastCanonicalBridgeSolverCPU {
    uint64_t binom_[40][40];
    // 12-bit chunked LUTs for O(1) combinadic ranking (supports up to 36 bits -> n = 18)
    uint32_t lut0_[4096];
    uint32_t lut1_[13][4096];
    uint64_t lut2_[20][4096];

    void init_tables() {
        for (int i = 0; i < 40; ++i) {
            binom_[i][0] = 1;
            for (int j = 1; j <= i; ++j) {
                binom_[i][j] = binom_[i - 1][j - 1] + binom_[i - 1][j];
            }
            for (int j = i + 1; j < 40; ++j) {
                binom_[i][j] = 0;
            }
        }

        for (int m = 0; m < 4096; ++m) {
            // Chunk 0: bits 0..11, starting count = 1
            {
                uint32_t r = 0;
                int c = 1;
                uint32_t tmp = m;
                while (tmp) {
                    int b = std::countr_zero(tmp);
                    r += static_cast<uint32_t>(binom_[b][c++]);
                    tmp &= tmp - 1;
                }
                lut0_[m] = r;
            }
            // Chunk 1: bits 12..23, offset by p0 in [0..12]
            for (int p0 = 0; p0 <= 12; ++p0) {
                uint32_t r = 0;
                int c = p0 + 1;
                uint32_t tmp = m;
                while (tmp) {
                    int b = std::countr_zero(tmp);
                    r += static_cast<uint32_t>(binom_[b + 12][c++]);
                    tmp &= tmp - 1;
                }
                lut1_[p0][m] = r;
            }
            // Chunk 2: bits 24..35, offset by p01 in [0..19]
            for (int p01 = 0; p01 < 20; ++p01) {
                uint64_t r = 0;
                int c = p01 + 1;
                uint32_t tmp = m;
                while (tmp) {
                    int b = std::countr_zero(tmp);
                    r += binom_[b + 24][c++];
                    tmp &= tmp - 1;
                }
                lut2_[p01][m] = r;
            }
        }
    }

    // Branchless O(1) combinadic rank for masks up to 32 bits
    inline uint64_t get_rank_mask32(std::uint32_t mask) const noexcept {
        const std::uint32_t m0 = mask & 0xFFFU;
        const std::uint32_t m1 = (mask >> 12) & 0xFFFU;
        const std::uint32_t m2 = mask >> 24;
        const int p0 = std::popcount(m0);
        const int p01 = std::popcount(mask & 0xFFFFFFU);
        return lut0_[m0] + lut1_[p0][m1] + lut2_[p01][m2];
    }

    // Unranks index in [0, binom(n_cards, k) - 1] into a bitmask with k bits set
    std::uint32_t unrank_mask(uint64_t idx, int n_cards, int k) const noexcept {
        std::uint32_t mask = 0;
        int rem_k = k;
        for (int b = n_cards - 1; b >= 0 && rem_k > 0; --b) {
            uint64_t c = binom_[b][rem_k];
            if (idx >= c) {
                idx -= c;
                mask |= (1U << b);
                --rem_k;
            }
        }
        return mask;
    }

    static inline std::uint32_t remove_two_bits(std::uint32_t m, int c1, int c2) noexcept {
        const std::uint32_t keep_mask = ~((1U << c1) | (1U << c2));
        return _pext_u32(m, keep_mask);
    }

public:
    FastCanonicalBridgeSolverCPU() {
        init_tables();
    }

    void solve_up_to(int max_n) {
        auto t_start = std::chrono::high_resolution_clock::now();
        std::vector<int8_t> prev_layer = {0};

        for (int k = 1; k <= max_n; ++k) {
            auto t0 = std::chrono::high_resolution_clock::now();
            const int num_cards = 2 * k;
            const std::uint32_t full_deck = (num_cards == 32) ? ~0U : ((1U << num_cards) - 1);
            const std::uint32_t sub_full_deck = (1U << (num_cards - 2)) - 1;

            const uint64_t M = binom_[num_cards][k];
            const bool is_final = (k == max_n);
            std::vector<int8_t> curr_layer;
            if (!is_final) {
                curr_layer.resize(M);
            }

            long long total_score = 0;
            int min_diff = 1000;
            int max_diff = -1000;
            constexpr uint64_t CHUNK_SIZE = 8192;
            const long long num_chunks = static_cast<long long>((M + CHUNK_SIZE - 1) / CHUNK_SIZE);

            #pragma omp parallel for reduction(+:total_score) reduction(min:min_diff) reduction(max:max_diff) schedule(dynamic, 1)
            for (long long c_idx = 0; c_idx < num_chunks; ++c_idx) {
                const uint64_t start_idx = static_cast<uint64_t>(c_idx) * CHUNK_SIZE;
                const uint64_t end_idx = std::min(M, start_idx + CHUNK_SIZE);

                std::uint32_t L = unrank_mask(start_idx, num_cards, k);
                long long local_sum = 0;

                for (uint64_t idx = start_idx; idx < end_idx; ++idx) {
                    const std::uint32_t F = full_deck ^ L;

                    int best_for_leader = -127;
                    for (std::uint32_t m = L & ~(L << 1); m != 0; m &= m - 1) {
                        const int c_lead = std::countr_zero(m);
                        const int min_card = std::countr_zero(F);
                        const std::uint32_t win_mask = (c_lead >= 31) ? 0 : (F & (~0U << (c_lead + 1)));

                        int worst_for_leader;
                        // Candidate 1: min_card
                        {
                            const int c_follow = min_card;
                            const int c1 = (c_lead < c_follow) ? c_lead : c_follow;
                            const int c2 = (c_lead < c_follow) ? c_follow : c_lead;
                            const std::uint32_t rem_L = remove_two_bits(L, c1, c2);

                            if (c_lead > c_follow) {
                                worst_for_leader = 1 + prev_layer[get_rank_mask32(rem_L)];
                            } else {
                                const std::uint32_t rem_F = sub_full_deck ^ rem_L;
                                worst_for_leader = -1 - prev_layer[get_rank_mask32(rem_F)];
                            }
                        }

                        // Candidate 2: min_win
                        if (win_mask != 0) {
                            const int min_win = std::countr_zero(win_mask);
                            if (min_win != min_card) {
                                const std::uint32_t rem_L = remove_two_bits(L, c_lead, min_win);
                                const std::uint32_t rem_F = sub_full_deck ^ rem_L;
                                const int score = -1 - prev_layer[get_rank_mask32(rem_F)];
                                worst_for_leader = std::min(worst_for_leader, score);
                            }
                        }

                        best_for_leader = std::max(best_for_leader, worst_for_leader);
                    }

                    int w = (best_for_leader + k) / 2;
                    int h = std::popcount(L >> k);
                    min_diff = std::min(min_diff, w - h);
                    max_diff = std::max(max_diff, w - h);

                    local_sum += best_for_leader;
                    if (!is_final) {
                        curr_layer[idx] = static_cast<int8_t>(best_for_leader);
                    }

                    // Advance L via Gosper's hack
                    std::uint32_t c = L & -L;
                    std::uint32_t r = L + c;
                    L = (((r ^ L) >> 2) / c) | r;
                }
                total_score += local_sum;
            }

            auto t1 = std::chrono::high_resolution_clock::now();
            double step_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
            double total_ms = std::chrono::duration<double, std::milli>(t1 - t_start).count();

            const double avg = static_cast<double>(total_score) / M;
            const auto g = std::gcd(std::abs(total_score), static_cast<long long>(M));
            const double mem_mb = static_cast<double>(prev_layer.size() + curr_layer.size()) / (1024.0 * 1024.0);

            std::println("n = {:2d}: {:>10} deals | sum = {:>10} | avg = {:>9.6f} ({:>8}/{:<8}) | w-h in [{:2d},{:2d}] | step = {:>7.1f} ms",
                         k, M, total_score, avg, total_score / g, static_cast<long long>(M) / g, min_diff, max_diff, step_ms);

            if (!is_final) {
                prev_layer = std::move(curr_layer);
            }
        }
    }
};

int main() {
    FastCanonicalBridgeSolverCPU solver;
    std::println("=== O(1)-LUT + Gosper-Streamed Canonical DP (CPU) ===");
    solver.solve_up_to(14);
}
