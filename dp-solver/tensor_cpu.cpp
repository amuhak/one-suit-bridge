#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <numeric>
#include <print>
#include <vector>

class TensorBridgeSolverCPU {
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

    int get_rank(std::uint32_t mask, int k) const noexcept {
        int r = 0;
        int count = 1;
        while (mask) {
            int bit = std::countr_zero(mask);
            r += binom_[bit][count++];
            mask &= mask - 1;
        }
        return r;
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
    TensorBridgeSolverCPU() {
        init_binom();
    }

    void solve_all(int n) {
        const int num_cards = 2 * n;
        auto t0 = std::chrono::high_resolution_clock::now();

        // Layer 0: k = 0, size 1x1, value 0
        std::vector<int8_t> prev_layer = {0};
        int prev_M = 1;

        for (int k = 1; k <= n; ++k) {
            auto combos = get_combinations(num_cards, k);
            const int M = static_cast<int>(combos.size());
            std::vector<int8_t> curr_layer(static_cast<size_t>(M) * M, 0);

            #pragma omp parallel for schedule(dynamic, 64)
            for (int i = 0; i < M; ++i) {
                const std::uint32_t L = combos[i];
                for (int j = 0; j < M; ++j) {
                    const std::uint32_t F = combos[j];
                    if ((L & F) != 0) continue;

                    int best_for_leader = -127;
                    for (std::uint32_t m = L & ~(L << 1); m != 0; m &= m - 1) {
                        const int c_lead = std::countr_zero(m);
                        const std::uint32_t rem_L = L ^ (1U << c_lead);
                        const int r_rem_L = get_rank(rem_L, k - 1);

                        const int min_card = std::countr_zero(F);
                        const std::uint32_t win_mask = F & static_cast<std::uint32_t>(~0ULL << (c_lead + 1));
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
                            const int r_rem_F = get_rank(rem_F, k - 1);

                            int score;
                            if (c_lead > c_follow) {
                                score = 1 + prev_layer[r_rem_L * prev_M + r_rem_F];
                            } else {
                                score = -1 - prev_layer[r_rem_F * prev_M + r_rem_L];
                            }
                            worst_for_leader = std::min(worst_for_leader, score);
                        }
                        best_for_leader = std::max(best_for_leader, worst_for_leader);
                    }
                    curr_layer[i * M + j] = static_cast<int8_t>(best_for_leader);
                }
            }

            prev_layer = std::move(curr_layer);
            prev_M = M;
        }

        // Now compute average for Layer n:
        auto combos_n = get_combinations(num_cards, n);
        const int M = static_cast<int>(combos_n.size());
        const std::uint32_t full_deck = (1U << num_cards) - 1;

        long long total_score = 0;
        for (int i = 0; i < M; ++i) {
            const std::uint32_t L = combos_n[i];
            const std::uint32_t F = full_deck ^ L;
            const int j = get_rank(F, n);
            total_score += prev_layer[i * M + j];
        }

        auto t1 = std::chrono::high_resolution_clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

        const double avg = static_cast<double>(total_score) / M;
        const auto g = std::gcd(std::abs(total_score), static_cast<long long>(M));
        std::println("n = {}: {:>5} deals, sum = {:>5}, avg = {:>9.6f} ({:>3}/{:<3}), time = {:>7.1f} ms",
                     n, M, total_score, avg, total_score / g, M / g, ms);
    }
};

int main() {
    TensorBridgeSolverCPU solver;
    std::println("=== Testing Dense Bottom-Up Tensor DP (CPU) ===");
    for (int n = 1; n <= 8; ++n) {
        solver.solve_all(n);
    }
}
