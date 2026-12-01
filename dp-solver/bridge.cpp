#include <algorithm>
#include <bit>
#include <cstdint>
#include <initializer_list>
#include <limits>
#include <numeric>
#include <print>
#include <span>
#include <unordered_map>

class BridgeSolver {
    std::unordered_map<std::uint64_t, int> memo_;

    static constexpr std::uint32_t to_mask(std::span<const int> hand) noexcept {
        std::uint32_t mask = 0;
        for (int card : hand) {
            mask |= (1U << card);
        }
        return mask;
    }

public:
    // Persistent cache across calls (ideal for Part (d)'s 3,432 deals at n = 7)
    int solve_masks(std::uint32_t lead, std::uint32_t follow) {
        // C++23 "deducing this" for zero-overhead recursive lambda
        auto dp = [this](this auto&& self, std::uint32_t L, std::uint32_t F) -> int {
            if (L == 0) return 0;

            const std::uint64_t key = (static_cast<std::uint64_t>(L) << 32) | F;
            if (auto it = memo_.find(key); it != memo_.end()) {
                return it->second;
            }

            int best_for_leader = std::numeric_limits<int>::min();

            // Iterate over set bits in L; skip lower bits of contiguous runs
            for (std::uint32_t m = L & ~(L << 1); m != 0; m &= m - 1) {
                const int c_lead = std::countr_zero(m);
                const std::uint32_t rem_L = L ^ (1U << c_lead);

                // Follower candidates (Part b):
                // 1. Lowest card overall: std::countr_zero(F)
                // 2. Lowest winning card: std::countr_zero(F & mask_above_c_lead)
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

    int solve(std::span<const int> hand_L, std::span<const int> hand_R, char leader = 'L') {
        const auto L = to_mask(hand_L);
        const auto R = to_mask(hand_R);
        return (leader == 'L') ? solve_masks(L, R) : -solve_masks(R, L);
    }

    int solve(std::initializer_list<int> hand_L, std::initializer_list<int> hand_R, char leader = 'L') {
        return solve(std::span{hand_L}, std::span{hand_R}, leader);
    }
};

int main() {
    BridgeSolver solver;

    // Worksheet examples & checks for Parts (a) and (b)
    std::println("=== Parts (a) & (b) Checks ===");
    std::println("S(8765-4321) = {}", solver.solve({8, 7, 6, 5}, {4, 3, 2, 1})); //  4
    std::println("S(4321-8765) = {}", solver.solve({4, 3, 2, 1}, {8, 7, 6, 5})); // -4
    std::println("S(642-531)   = {}", solver.solve({6, 4, 2}, {5, 3, 1}));       //  1 (Part a)
    std::println("S(643-521)   = {}", solver.solve({6, 4, 3}, {5, 2, 1}));       //  1 (Part b)
    std::println("S(8642-7531) = {}", solver.solve({8, 6, 4, 2}, {7, 5, 3, 1})); //  0 (Part b)

    // Part (d): Average score over all deals for n up to 7
    std::println("\n=== Part (d): Average S over all deals ===");
    std::println("{:>3} | {:>11} | {:>12} | {:>12} | {:>12}", "n", "Total Deals", "Sum(S)", "Average S", "Fraction");
    std::println("{:-^3}-+-{:-^11}-+-{:-^12}-+-{:-^12}-+-{:-^12}", "", "", "", "", "");

    for (int n = 1; n <= 7; ++n) {
        const std::uint32_t full_deck = ((1U << (2 * n)) - 1) << 1;
        long long total_score = 0;
        long long total_deals = 0;

        std::uint32_t mask = (1U << n) - 1;
        const std::uint32_t limit = 1U << (2 * n);

        while (mask < limit) {
            const std::uint32_t L = mask << 1;
            const std::uint32_t R = full_deck ^ L;

            const int score = solver.solve_masks(L, R);
            total_score += score;
            ++total_deals;

            const std::uint32_t c = mask & -mask;
            const std::uint32_t r = mask + c;
            mask = (((r ^ mask) >> 2) / c) | r;
        }

        const double avg = static_cast<double>(total_score) / total_deals;
        const auto g = std::gcd(std::abs(total_score), total_deals);
        const long long num = total_score / g;
        const long long den = total_deals / g;

        std::println("{:>3} | {:>11} | {:>12} | {:>12.6f} | {:>6}/{:<5}",
                     n, total_deals, total_score, avg, num, den);
    }
}
