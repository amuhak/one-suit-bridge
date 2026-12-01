#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <numeric>
#include <print>
#include <vector>

class FlattenedBridgeSolverCPU {
    int binom_[33][33];

    void init_binom() {
        for (int i = 0; i <= 32; ++i) {
            binom_[i][0] = 1;
            for (int j = 1; j <= i; ++j) {
                binom_[i][j] = binom_[i - 1][j - 1] + binom_[i - 1][j];
            }
            for (int j = i + 1; j <= 32; ++j) {
                binom_[i][j] = 0;
            }
        }
    }

    int get_rank_mask(std::uint32_t mask) const noexcept {
        int r = 0;
        int count = 1;
        while (mask) {
            int bit = std::countr_zero(mask);
            r += binom_[bit][count++];
            mask &= mask - 1;
        }
        return r;
    }

    // Maps (L, F) -> dense flat index in [0, binom(2n, 2k)*binom(2k, k) - 1]
    int get_packed_index(std::uint32_t L, std::uint32_t F, int k) const noexcept {
        const std::uint32_t U = L | F;
        const int rank_U = get_rank_mask(U);

        int rank_L = 0;
        int count = 1;
        std::uint32_t m = L;
        while (m) {
            int b = std::countr_zero(m);
            int rel_pos = std::popcount(U & ((1U << b) - 1));
            rank_L += binom_[rel_pos][count++];
            m &= m - 1;
        }

        return rank_U * binom_[2 * k][k] + rank_L;
    }

    std::vector<std::uint32_t> get_combinations(int n_cards, int k) const {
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

public:
    FlattenedBridgeSolverCPU() {
        init_binom();
    }

    void solve_all(int n) {
        const int num_cards = 2 * n;
        auto t0 = std::chrono::high_resolution_clock::now();

        // Layer 0 has 1 state: value 0
        std::vector<int8_t> prev_layer = {0};

        for (int k = 1; k <= n; ++k) {
            // Pool of 2k cards from 2n
            const auto pools = get_combinations(num_cards, 2 * k);
            // Relative k-subsets of 2k cards
            const auto rel_subsets = get_combinations(2 * k, k);

            const size_t num_pools = pools.size();
            const size_t num_rel = rel_subsets.size();
            const size_t total_states = num_pools * num_rel;

            std::vector<int8_t> curr_layer(total_states, 0);

            #pragma omp parallel for schedule(dynamic, 128)
            for (int p_idx = 0; p_idx < static_cast<int>(num_pools); ++p_idx) {
                const std::uint32_t U = pools[p_idx];

                // Extract bit positions of U
                int u_bits[32];
                int n_u = 0;
                std::uint32_t temp_u = U;
                while (temp_u) {
                    u_bits[n_u++] = std::countr_zero(temp_u);
                    temp_u &= temp_u - 1;
                }

                for (size_t r_idx = 0; r_idx < num_rel; ++r_idx) {
                    const std::uint32_t rel_L = rel_subsets[r_idx];

                    // Construct L and F
                    std::uint32_t L = 0;
                    for (int b = 0; b < n_u; ++b) {
                        if (rel_L & (1U << b)) {
                            L |= (1U << u_bits[b]);
                        }
                    }
                    const std::uint32_t F = U ^ L;

                    int best_for_leader = -127;
                    for (std::uint32_t m = L & ~(L << 1); m != 0; m &= m - 1) {
                        const int c_lead = std::countr_zero(m);
                        const std::uint32_t rem_L = L ^ (1U << c_lead);

                        const int min_card = std::countr_zero(F);
                        const std::uint32_t win_mask = (c_lead >= 31) ? 0 : (F & static_cast<std::uint32_t>(~0ULL << (c_lead + 1)));
                        int candidates[2] = {min_card, min_card};
                        int num_c = 1;
                        if (win_mask != 0) {
                            int min_win = std::countr_zero(win_mask);
                            if (min_win != min_card) {
                                candidates[num_c++] = min_win;
                            }
                        }

                        int worst_for_leader = 127;
                        for (int c_idx = 0; c_idx < num_c; ++c_idx) {
                            const int c_follow = candidates[c_idx];
                            const std::uint32_t rem_F = F ^ (1U << c_follow);

                            int score;
                            if (c_lead > c_follow) {
                                const int idx_sub = get_packed_index(rem_L, rem_F, k - 1);
                                score = 1 + prev_layer[idx_sub];
                            } else {
                                const int idx_sub = get_packed_index(rem_F, rem_L, k - 1);
                                score = -1 - prev_layer[idx_sub];
                            }
                            worst_for_leader = std::min(worst_for_leader, score);
                        }
                        best_for_leader = std::max(best_for_leader, worst_for_leader);
                    }

                    curr_layer[p_idx * num_rel + r_idx] = static_cast<int8_t>(best_for_leader);
                }
            }

            prev_layer = std::move(curr_layer);
        }

        // Layer n: pool size is 2n, so pool is full_deck (only 1 pool!)
        // States in Layer n are exactly the deals: (L, full_deck ^ L)
        const auto combos_n = get_combinations(num_cards, n);
        const int M = static_cast<int>(combos_n.size());
        const std::uint32_t full_deck = (1U << num_cards) - 1;

        long long total_score = 0;
        for (int i = 0; i < M; ++i) {
            const std::uint32_t L = combos_n[i];
            const std::uint32_t F = full_deck ^ L;
            const int idx = get_packed_index(L, F, n);
            total_score += prev_layer[idx];
        }

        auto t1 = std::chrono::high_resolution_clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

        const double avg = static_cast<double>(total_score) / M;
        const auto g = std::gcd(std::abs(total_score), static_cast<long long>(M));
        std::println("n = {:2d}: {:>7} deals, sum = {:>7}, avg = {:>9.6f} ({:>5}/{:<5}), mem = {:>6.2f} MB, time = {:>8.1f} ms",
                     n, M, total_score, avg, total_score / g, M / g, (double)prev_layer.size() / (1024 * 1024), ms);
    }
};

int main() {
    FlattenedBridgeSolverCPU solver;
    std::println("=== 100% Flattened Disjoint Bottom-Up DP (CPU) ===");
    for (int n = 1; n <= 10; ++n) {
        solver.solve_all(n);
    }
}
