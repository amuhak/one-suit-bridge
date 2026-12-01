#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <initializer_list>
#include <limits>
#include <numeric>
#include <print>
#include <span>
#include <unordered_map>
#include <vector>

class BridgeSolver {
public:
    std::unordered_map<std::uint64_t, int> memo_;

    void clear() { memo_.clear(); }

    static constexpr std::uint32_t to_mask(std::span<const int> hand) noexcept {
        std::uint32_t mask = 0;
        for (int card : hand) {
            mask |= (1U << card);
        }
        return mask;
    }

    int solve_masks(std::uint32_t lead, std::uint32_t follow) {
        auto dp = [this](this auto&& self, std::uint32_t L, std::uint32_t F) -> int {
            if (L == 0) return 0;

            const std::uint64_t key = (static_cast<std::uint64_t>(L) << 32) | F;
            if (auto it = memo_.find(key); it != memo_.end()) {
                return it->second;
            }

            int best_for_leader = std::numeric_limits<int>::min();

            for (std::uint32_t m = L & ~(L << 1); m != 0; m &= m - 1) {
                const int c_lead = std::countr_zero(m);
                const std::uint32_t rem_L = L ^ (1U << c_lead);

                const int min_card = std::countr_zero(F);
                const std::uint32_t win_mask = F & static_cast<std::uint32_t>(~0ULL << (c_lead + 1));

                int candidates[2] = {min_card, min_card};
                int num_candidates = 1;
                if (win_mask != 0) {
                    const int min_win = std::countr_zero(win_mask);
                    if (min_win != min_card) {
                        candidates[num_candidates++] = min_win;
                    }
                }

                int worst_for_leader = std::numeric_limits<int>::max();
                for (int i = 0; i < num_candidates; ++i) {
                    const int c_follow = candidates[i];
                    const std::uint32_t rem_F = F ^ (1U << c_follow);

                    const int score = (c_lead > c_follow)
                        ?  1 + self(rem_L, rem_F)
                        : -1 - self(rem_F, rem_L);

                    worst_for_leader = std::min(worst_for_leader, score);
                }

                best_for_leader = std::max(best_for_leader, worst_for_leader);
            }

            return memo_[key] = best_for_leader;
        };

        return dp(lead, follow);
    }
};

int main() {
    BridgeSolver solver;

    std::println("=== Benchmarking All Deals (Part d style) ===");
    for (int n = 7; n <= 9; ++n) {
        solver.clear();
        auto t0 = std::chrono::high_resolution_clock::now();

        const std::uint32_t full_deck = ((1U << (2 * n)) - 1) << 1;
        long long total_score = 0;
        long long total_deals = 0;

        std::uint32_t mask = (1U << n) - 1;
        const std::uint32_t limit = 1U << (2 * n);

        while (mask < limit) {
            const std::uint32_t L = mask << 1;
            const std::uint32_t R = full_deck ^ L;

            total_score += solver.solve_masks(L, R);
            ++total_deals;

            const std::uint32_t c = mask & -mask;
            const std::uint32_t r = mask + c;
            mask = (((r ^ mask) >> 2) / c) | r;
        }

        auto t1 = std::chrono::high_resolution_clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

        std::println("n = {}: {:>6} deals, sum = {:>6}, avg = {:>9.6f}, states = {:>8}, time = {:>8.1f} ms",
                     n, total_deals, total_score, (double)total_score / total_deals, solver.memo_.size(), ms);
    }

    std::println("\n=== Benchmarking Single Interlaced Deal (Part e style) ===");
    for (int n = 8; n <= 14; ++n) {
        solver.clear();
        auto t0 = std::chrono::high_resolution_clock::now();

        std::uint32_t L = 0, R = 0;
        for (int i = 1; i <= n; ++i) {
            L |= (1U << (2 * i));     // Even
            R |= (1U << (2 * i - 1)); // Odd
        }

        int score = solver.solve_masks(L, R);
        auto t1 = std::chrono::high_resolution_clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

        std::println("n = {:2d}: S = {:2d}, states = {:>8}, time = {:>8.2f} ms",
                     n, score, solver.memo_.size(), ms);
    }
}
