#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <immintrin.h>
#include <limits>
#include <numeric>
#include <unordered_map>
#include <vector>

#ifdef __linux__
#include <fstream>
#include <string>
#include <sys/resource.h>
#endif

static double get_vmrss_mib() {
#ifdef __linux__
    std::ifstream f("/proc/self/status");
    std::string line;
    while (std::getline(f, line)) {
        if (line.rfind("VmRSS:", 0) == 0) {
            long kb = 0;
            if (std::sscanf(line.c_str(), "VmRSS: %ld", &kb) == 1) {
                return static_cast<double>(kb) / 1024.0;
            }
        }
    }
#endif
    return -1.0;
}

static double get_maxrss_mib() {
#ifdef __linux__
    struct rusage ru{};
    if (getrusage(RUSAGE_SELF, &ru) == 0) {
        return static_cast<double>(ru.ru_maxrss) / 1024.0;
    }
#endif
    return -1.0;
}

static long long igcd(long long a, long long b) {
    a = std::abs(a);
    b = std::abs(b);
    while (b) {
        long long t = a % b;
        a = b;
        b = t;
    }
    return a ? a : 1;
}

// ============================================================================
// Stage 1: Top-down bitmask hash memoization (from bridge.cpp / benchmark.cpp)
// ============================================================================
class Stage1HashSolver {
public:
    std::unordered_map<std::uint64_t, int> memo_;

    void clear() {
        std::unordered_map<std::uint64_t, int>().swap(memo_);
    }

    int dp(std::uint32_t L, std::uint32_t F) {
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
            const std::uint32_t win_mask = (c_lead >= 31) ? 0U : (F & (~0U << (c_lead + 1)));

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
                    ?  1 + dp(rem_L, rem_F)
                    : -1 - dp(rem_F, rem_L);

                worst_for_leader = std::min(worst_for_leader, score);
            }
            best_for_leader = std::max(best_for_leader, worst_for_leader);
        }

        return memo_[key] = best_for_leader;
    }
};

static void run_stage1(int max_n, double max_step_sec) {
    std::printf("=== Stage 1: Top-down bitmask hash (1 CPU thread) ===\n");
    Stage1HashSolver solver;

    for (int n = 7; n <= max_n; ++n) {
        solver.clear();
        auto t0 = std::chrono::high_resolution_clock::now();

        const std::uint32_t full_deck = ((1U << (2 * n)) - 1U) << 1;
        long long total_score = 0;
        long long total_deals = 0;

        std::uint32_t mask = (1U << n) - 1U;
        const std::uint32_t limit = 1U << (2 * n);

        while (mask < limit) {
            const std::uint32_t L = mask << 1;
            const std::uint32_t R = full_deck ^ L;
            total_score += solver.dp(L, R);
            ++total_deals;

            const std::uint32_t c = mask & (~mask + 1U);
            const std::uint32_t r = mask + c;
            mask = (((r ^ mask) >> 2) / c) | r;
        }

        auto t1 = std::chrono::high_resolution_clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        long long g = igcd(total_score, total_deals);
        double rss_mib = get_vmrss_mib();
        double hwm_mib = get_maxrss_mib();

        std::printf("n = %2d | deals = %10lld | sum = %10lld | avg = %9.6f (%lld/%lld) | states = %10zu | VmRSS = %7.2f MiB | VmHWM = %7.2f MiB | time = %9.1f ms\n",
                    n, total_deals, total_score,
                    static_cast<double>(total_score) / total_deals,
                    total_score / g, total_deals / g,
                    solver.memo_.size(), rss_mib, hwm_mib, ms);
        std::fflush(stdout);

        if (n >= 10 && ms > max_step_sec * 1000.0) {
            std::printf("Stopped Stage 1 after step time exceeded %.1f s.\n", max_step_sec);
            break;
        }
    }
}

// ============================================================================
// Stage 3: Disjoint union flattened bottom-up DP (OpenMP CPU, 64-bit safe idx)
// ============================================================================
class Stage3FlattenedSolver {
    std::uint64_t binom_[33][33]{};

    void init_binom() {
        for (int i = 0; i <= 32; ++i) {
            binom_[i][0] = 1;
            for (int j = 1; j <= i; ++j) {
                binom_[i][j] = binom_[i - 1][j - 1] + binom_[i - 1][j];
            }
        }
    }

    std::size_t get_rank_mask(std::uint32_t mask) const noexcept {
        std::size_t r = 0;
        int count = 1;
        while (mask) {
            int bit = std::countr_zero(mask);
            r += binom_[bit][count++];
            mask &= mask - 1U;
        }
        return r;
    }

    std::size_t get_packed_index(std::uint32_t L, std::uint32_t F, int k) const noexcept {
        const std::uint32_t U = L | F;
        const std::size_t rank_U = get_rank_mask(U);

        std::size_t rank_L = 0;
        int count = 1;
        std::uint32_t m = L;
        while (m) {
            int b = std::countr_zero(m);
            int rel_pos = std::popcount(U & ((1U << b) - 1U));
            rank_L += binom_[rel_pos][count++];
            m &= m - 1U;
        }

        return rank_U * binom_[2 * k][k] + rank_L;
    }

    std::vector<std::uint32_t> get_combinations(int n_cards, int k) const {
        std::vector<std::uint32_t> result;
        result.reserve(binom_[n_cards][k]);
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

public:
    Stage3FlattenedSolver() { init_binom(); }

    double solve_one(int n) const {
        const int num_cards = 2 * n;
        auto t0 = std::chrono::high_resolution_clock::now();

        std::vector<std::int8_t> prev_layer = {0};
        std::size_t peak_two_layer_bytes = 1;

        for (int k = 1; k <= n; ++k) {
            const auto pools = get_combinations(num_cards, 2 * k);
            const auto rel_subsets = get_combinations(2 * k, k);

            const std::size_t num_pools = pools.size();
            const std::size_t num_rel = rel_subsets.size();
            const std::size_t total_states = num_pools * num_rel;

            std::vector<std::int8_t> curr_layer(total_states, 0);
            peak_two_layer_bytes = std::max(peak_two_layer_bytes, prev_layer.size() + curr_layer.size());

            #pragma omp parallel for schedule(dynamic, 64)
            for (long long p_idx = 0; p_idx < static_cast<long long>(num_pools); ++p_idx) {
                const std::uint32_t U = pools[p_idx];

                int u_bits[32];
                int n_u = 0;
                std::uint32_t temp_u = U;
                while (temp_u) {
                    u_bits[n_u++] = std::countr_zero(temp_u);
                    temp_u &= temp_u - 1U;
                }

                for (std::size_t r_idx = 0; r_idx < num_rel; ++r_idx) {
                    const std::uint32_t rel_L = rel_subsets[r_idx];
                    std::uint32_t L = 0;
                    for (int b = 0; b < n_u; ++b) {
                        if (rel_L & (1U << b)) {
                            L |= (1U << u_bits[b]);
                        }
                    }
                    const std::uint32_t F = U ^ L;

                    int best_for_leader = -127;
                    for (std::uint32_t m = L & ~(L << 1); m != 0; m &= m - 1U) {
                        const int c_lead = std::countr_zero(m);
                        const std::uint32_t rem_L = L ^ (1U << c_lead);

                        const int min_card = std::countr_zero(F);
                        const std::uint32_t win_mask = (c_lead >= 31) ? 0U : (F & (~0U << (c_lead + 1)));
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
                                score = 1 + prev_layer[get_packed_index(rem_L, rem_F, k - 1)];
                            } else {
                                score = -1 - prev_layer[get_packed_index(rem_F, rem_L, k - 1)];
                            }
                            worst_for_leader = std::min(worst_for_leader, score);
                        }
                        best_for_leader = std::max(best_for_leader, worst_for_leader);
                    }

                    curr_layer[static_cast<std::size_t>(p_idx) * num_rel + r_idx] = static_cast<std::int8_t>(best_for_leader);
                }
            }

            prev_layer.swap(curr_layer);
        }

        const auto combos_n = get_combinations(num_cards, n);
        const std::size_t M = combos_n.size();
        const std::uint32_t full_deck = (1U << num_cards) - 1U;

        long long total_score = 0;
        for (std::size_t i = 0; i < M; ++i) {
            const std::uint32_t L = combos_n[i];
            const std::uint32_t F = full_deck ^ L;
            total_score += prev_layer[get_packed_index(L, F, n)];
        }

        auto t1 = std::chrono::high_resolution_clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        long long g = igcd(total_score, static_cast<long long>(M));
        double table_mib = static_cast<double>(peak_two_layer_bytes) / (1024.0 * 1024.0);
        double rss_mib = get_vmrss_mib();
        double hwm_mib = get_maxrss_mib();

        std::printf("n = %2d | deals = %10zu | sum = %10lld | avg = %9.6f (%lld/%lld) | Peak2Layer = %8.2f MiB | VmRSS = %8.2f MiB | VmHWM = %8.2f MiB | time = %9.1f ms\n",
                    n, M, total_score,
                    static_cast<double>(total_score) / M,
                    total_score / g, static_cast<long long>(M) / g,
                    table_mib, rss_mib, hwm_mib, ms);
        std::fflush(stdout);
        return ms;
    }
};

static void run_stage3(int max_n, double max_step_sec) {
    std::printf("=== Stage 3: Disjoint union indexing (OpenMP CPU) ===\n");
    Stage3FlattenedSolver solver;
    for (int n = 1; n <= max_n; ++n) {
        double ms = solver.solve_one(n);
        if (n >= 10 && ms > max_step_sec * 1000.0) {
            std::printf("Stopped Stage 3 after step time exceeded %.1f s.\n", max_step_sec);
            break;
        }
    }
}

// ============================================================================
// Stage 4: Relabeled states + 12-bit chunk LUTs (OpenMP CPU + BMI2, 64-bit)
// ============================================================================
class Stage4CanonicalSolver {
    std::uint64_t binom_[40][40]{};
    std::uint32_t lut0_[4096]{};
    std::uint32_t lut1_[13][4096]{};
    std::uint64_t lut2_[25][4096]{};

    void init_tables() {
        for (int i = 0; i < 40; ++i) {
            binom_[i][0] = 1;
            for (int j = 1; j <= i; ++j) {
                binom_[i][j] = binom_[i - 1][j - 1] + binom_[i - 1][j];
            }
        }

        for (std::uint32_t m = 0; m < 4096; ++m) {
            {
                std::uint32_t r = 0;
                int c = 1;
                std::uint32_t tmp = m;
                while (tmp) {
                    int b = std::countr_zero(tmp);
                    r += static_cast<std::uint32_t>(binom_[b][c++]);
                    tmp &= tmp - 1U;
                }
                lut0_[m] = r;
            }
            for (int p0 = 0; p0 <= 12; ++p0) {
                std::uint32_t r = 0;
                int c = p0 + 1;
                std::uint32_t tmp = m;
                while (tmp) {
                    int b = std::countr_zero(tmp);
                    r += static_cast<std::uint32_t>(binom_[b + 12][c++]);
                    tmp &= tmp - 1U;
                }
                lut1_[p0][m] = r;
            }
            for (int p01 = 0; p01 <= 24; ++p01) {
                std::uint64_t r = 0;
                int c = p01 + 1;
                std::uint32_t tmp = m;
                while (tmp) {
                    int b = std::countr_zero(tmp);
                    r += binom_[b + 24][c++];
                    tmp &= tmp - 1U;
                }
                lut2_[p01][m] = r;
            }
        }
    }

    inline std::uint64_t get_rank_mask36(std::uint64_t mask) const noexcept {
        const std::uint32_t m0 = static_cast<std::uint32_t>(mask) & 0xFFFU;
        const std::uint32_t m1 = static_cast<std::uint32_t>(mask >> 12) & 0xFFFU;
        const std::uint32_t m2 = static_cast<std::uint32_t>(mask >> 24) & 0xFFFU;
        const int p0 = std::popcount(m0);
        const int p01 = p0 + std::popcount(m1);
        return lut0_[m0] + lut1_[p0][m1] + lut2_[p01][m2];
    }

    std::uint64_t unrank_mask(std::uint64_t idx, int n_cards, int k) const noexcept {
        std::uint64_t mask = 0;
        int rem_k = k;
        for (int b = n_cards - 1; b >= 0 && rem_k > 0; --b) {
            std::uint64_t c = binom_[b][rem_k];
            if (idx >= c) {
                idx -= c;
                mask |= (1ULL << b);
                --rem_k;
            }
        }
        return mask;
    }

    static inline std::uint64_t remove_two_bits(std::uint64_t m, int c1, int c2) noexcept {
        const std::uint64_t keep_mask = ~((1ULL << c1) | (1ULL << c2));
        return _pext_u64(m, keep_mask);
    }

public:
    Stage4CanonicalSolver() { init_tables(); }

    void solve_up_to(int max_n, double max_step_sec) {
        std::printf("=== Stage 4: Relabeled states + 12-bit LUTs (OpenMP CPU, 64-bit) ===\n");
        std::vector<std::int8_t> prev_layer = {0};

        for (int k = 1; k <= max_n; ++k) {
            auto t0 = std::chrono::high_resolution_clock::now();
            const int num_cards = 2 * k;
            const std::uint64_t full_deck = (1ULL << num_cards) - 1ULL;
            const std::uint64_t sub_full_deck = (1ULL << (num_cards - 2)) - 1ULL;

            const std::uint64_t M = binom_[num_cards][k];
            const bool is_final = (k == max_n);
            std::vector<std::int8_t> curr_layer;
            if (!is_final) {
                curr_layer.resize(M);
            }

            long long total_score = 0;
            constexpr std::uint64_t CHUNK_SIZE = 8192;
            const long long num_chunks = static_cast<long long>((M + CHUNK_SIZE - 1) / CHUNK_SIZE);

            #pragma omp parallel for reduction(+:total_score) schedule(dynamic, 1)
            for (long long c_idx = 0; c_idx < num_chunks; ++c_idx) {
                const std::uint64_t start_idx = static_cast<std::uint64_t>(c_idx) * CHUNK_SIZE;
                const std::uint64_t end_idx = std::min(M, start_idx + CHUNK_SIZE);

                std::uint64_t L = unrank_mask(start_idx, num_cards, k);
                long long local_sum = 0;

                for (std::uint64_t idx = start_idx; idx < end_idx; ++idx) {
                    const std::uint64_t F = full_deck ^ L;

                    int best_for_leader = -127;
                    for (std::uint64_t m = L & ~(L << 1); m != 0; m &= m - 1ULL) {
                        const int c_lead = std::countr_zero(m);
                        const int min_card = std::countr_zero(F);
                        const std::uint64_t win_mask = F & (~0ULL << (c_lead + 1));

                        int worst_for_leader;
                        {
                            const int c_follow = min_card;
                            const int c1 = (c_lead < c_follow) ? c_lead : c_follow;
                            const int c2 = (c_lead < c_follow) ? c_follow : c_lead;
                            const std::uint64_t rem_L = remove_two_bits(L, c1, c2);

                            if (c_lead > c_follow) {
                                worst_for_leader = 1 + prev_layer[get_rank_mask36(rem_L)];
                            } else {
                                const std::uint64_t rem_F = sub_full_deck ^ rem_L;
                                worst_for_leader = -1 - prev_layer[get_rank_mask36(rem_F)];
                            }
                        }

                        if (win_mask != 0) {
                            const int min_win = std::countr_zero(win_mask);
                            if (min_win != min_card) {
                                const std::uint64_t rem_L = remove_two_bits(L, c_lead, min_win);
                                const std::uint64_t rem_F = sub_full_deck ^ rem_L;
                                const int score = -1 - prev_layer[get_rank_mask36(rem_F)];
                                worst_for_leader = std::min(worst_for_leader, score);
                            }
                        }

                        best_for_leader = std::max(best_for_leader, worst_for_leader);
                    }

                    local_sum += best_for_leader;
                    if (!is_final) {
                        curr_layer[idx] = static_cast<std::int8_t>(best_for_leader);
                    }

                    if (idx + 1 < end_idx) {
                        const std::uint64_t c = L & (~L + 1ULL);
                        const std::uint64_t r = L + c;
                        L = (((r ^ L) >> 2) / c) | r;
                    }
                }
                total_score += local_sum;
            }

            auto t1 = std::chrono::high_resolution_clock::now();
            double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
            long long g = igcd(total_score, static_cast<long long>(M));
            double two_layer_mib = static_cast<double>(prev_layer.size() + curr_layer.size()) / (1024.0 * 1024.0);
            double rss_mib = get_vmrss_mib();
            double hwm_mib = get_maxrss_mib();

            std::printf("n = %2d | deals = %11llu | sum = %12lld | avg = %9.6f (%lld/%lld) | Peak2Layer = %8.2f MiB | VmRSS = %8.2f MiB | VmHWM = %8.2f MiB | step = %9.2f ms\n",
                        k, static_cast<unsigned long long>(M), total_score,
                        static_cast<double>(total_score) / M,
                        total_score / g, static_cast<long long>(M) / g,
                        two_layer_mib, rss_mib, hwm_mib, ms);
            std::fflush(stdout);

            if (!is_final) {
                prev_layer.swap(curr_layer);
            }
            if (k >= 10 && ms > max_step_sec * 1000.0) {
                std::printf("Stopped Stage 4 after step time exceeded %.1f s.\n", max_step_sec);
                break;
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 2) {
        std::printf("Usage: %s <stage: 1|3|4> [max_n] [max_step_sec]\n", argv[0]);
        return 1;
    }
    int stage = std::atoi(argv[1]);
    double max_step_sec = (argc >= 4) ? std::atof(argv[3]) : 60.0;

    if (stage == 1) {
        int max_n = (argc >= 3) ? std::atoi(argv[2]) : 11;
        run_stage1(max_n, max_step_sec);
    } else if (stage == 3) {
        int max_n = (argc >= 3) ? std::atoi(argv[2]) : 12;
        run_stage3(max_n, max_step_sec);
    } else if (stage == 4) {
        int max_n = (argc >= 3) ? std::atoi(argv[2]) : 18;
        Stage4CanonicalSolver solver;
        solver.solve_up_to(max_n, max_step_sec);
    } else {
        std::printf("Unknown stage %d (use 1, 3, or 4)\n", stage);
        return 1;
    }
    return 0;
}
