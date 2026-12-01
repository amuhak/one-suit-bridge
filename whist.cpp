// Single-suit whist value via Wästlund (2005) Thm 8.1 + 9.1, O(n) per deal.
//   whist exact N        : sum of S over all C(2n,n) deals for n = 1..N (leader = West on lead)
//   whist sample n M seed: Monte Carlo over M random deals of size n
// Leader cards = bits set in w (rank 0 = lowest). S = 2*floor((n+H)/2) - n.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <algorithm>
#include <cmath>
#include <omp.h>

struct Stats { long long sum = 0, cost = 0, zero = 0, exc = 0, cnt = 0; };

struct Solver {
    int n;
    std::vector<int> e, P, hist;  // e[i] (1-based): # follower cards below W_i
    explicit Solver(int n) : n(n), e(n + 2), P(n + 2), hist(2 * n + 3) {}
    inline int A(int i, int j) const { return j <= e[i] ? 1 : -1; }

    // owner[r] = 1 if rank r belongs to West (leader). Returns H; flags for diagnostics.
    int H(const uint8_t* owner, bool& zero, bool& exc) {
        zero = exc = false;
        int wi = 0, below = 0;
        for (int r = 0; r < 2 * n; ++r) {
            if (owner[r]) e[++wi] = below; else ++below;
        }
        if (e[1] == n) return n;       // all West cards above all East cards
        if (e[n] == 0) return -n;      // all East cards high
        // T_k = 2*P_k - (n-|k|),  P_k = #{i : e_i - i >= k} - max(0,-k)
        std::fill(hist.begin(), hist.end(), 0);
        for (int i = 1; i <= n; ++i) ++hist[e[i] - i + n];  // d in [-n, n-1]
        int lo = 0, hi = 0, ge = 0;
        bool found = false;
        // scan k from n-1 down to -n+1; ge = #{d >= k}
        for (int k = n - 1; k >= -n + 1 && !found; --k) {
            ge += hist[k + n];
            int Pk = ge - (k < 0 ? -k : 0);
            int Tk = 2 * Pk - (n - (k < 0 ? -k : k));
            if (Tk == 0) { zero = true; return k; }
            if (Tk > 0) { lo = k; hi = k + 1; found = true; }  // T_{k+1} < 0 since scanned already
        }
        bool eastAce = !owner[2 * n - 1];
        if (eastAce) {
            if (hi < 0) return lo;
            int s2 = 0;
            for (int i = 2; i <= n - 1 - hi; ++i) s2 += A(i, i + hi);
            if (s2 < 0) return lo;
            int top = n - hi - 1;  // second sum: i = 2k+1 .. top
            // suffix sums of A(i,i+hi), prefix sums of A(i,i+lo)
            int suf = 0;
            std::vector<int>& S = P;
            for (int i = top; i >= 2; --i) { suf += A(i, i + hi); S[i] = suf; }
            int pre = 0;
            for (int m = 2; 2 * ((m) / 2) + 1 <= top; ++m) {
                pre += A(m, m + lo);
                if (m % 2 == 0 && pre > 0 && S[m + 1] > 0) { exc = true; return hi; }
            }
            return lo;
        } else {
            if (lo > 0) return hi;
            int s2 = 0;
            for (int c = 2; c <= n + lo - 1; ++c) s2 += A(c - lo, c);
            if (s2 > 0) return hi;
            int top = n + lo - 1;
            int suf = 0;
            std::vector<int>& S = P;
            for (int c = top; c >= 2; --c) { suf += A(c - lo, c); S[c] = suf; }
            int pre = 0;
            for (int m = 2; 2 * ((m) / 2) + 1 <= top; ++m) {
                pre += A(m - hi, m);
                if (m % 2 == 0 && pre < 0 && S[m + 1] < 0) { exc = true; return lo; }
            }
            return hi;
        }
    }
};

static inline uint64_t splitmix(uint64_t& x) {
    uint64_t z = (x += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static void add(Stats& st, int n, int H, bool zero, bool exc) {
    int S = 2 * ((n + H) >> 1) - n;  // floor for H >= -n
    if (((n + H) & 1) != 0) { S = 2 * ((n + H - 1) / 2) - n; ++st.cost; }
    st.sum += S; st.zero += zero; st.exc += exc; ++st.cnt;
}

static unsigned long long binom(int a, int b) {
    if (b < 0 || b > a) return 0;
    unsigned long long r = 1;
    for (int i = 1; i <= b; ++i) r = r * (a - b + i) / i;
    return r;
}

// Enumerate deals with colex rank in [lo, hi) for hand size n.
static Stats enumerate(int n, unsigned long long lo, unsigned long long hi) {
    unsigned long long total = hi - lo;
    int T = omp_get_max_threads();
    unsigned long long chunks = std::max<unsigned long long>(1, std::min<unsigned long long>(total, 4096ULL * T));
    std::vector<Stats> per(T);
#pragma omp parallel
    {
        Solver sv(n);
        std::vector<uint8_t> owner(2 * n);
        Stats& st = per[omp_get_thread_num()];
#pragma omp for schedule(dynamic, 1)
        for (long long c = 0; c < (long long)chunks; ++c) {
            unsigned long long a = lo + total * c / chunks, b = lo + total * (c + 1) / chunks;
            if (a == b) continue;
            // unrank a-th n-subset of {0..2n-1} in colex order
            uint64_t w = 0; unsigned long long r = a;
            for (int k = n; k >= 1; --k) {
                int p = k - 1;
                while (binom(p + 1, k) <= r) ++p;
                r -= binom(p, k); w |= 1ULL << p;
            }
            for (unsigned long long idx = a; idx < b; ++idx) {
                for (int q = 0; q < 2 * n; ++q) owner[q] = (w >> q) & 1;
                bool z, x; int H = sv.H(owner.data(), z, x);
                add(st, n, H, z, x);
                uint64_t cc = w & (0 - w), rr = w + cc;  // Gosper
                w = (((rr ^ w) >> 2) / cc) | rr;
            }
        }
    }
    Stats s; for (auto& p : per) { s.sum += p.sum; s.cost += p.cost; s.zero += p.zero; s.exc += p.exc; s.cnt += p.cnt; }
    return s;
}

int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: whist exact N | whist part n i K | whist sample n M [seed]\n"); return 1; }
    std::string mode = argv[1];
    if (mode == "exact") {
        int N = atoi(argv[2]);
        for (int n = 1; n <= N; ++n) {
            double t0 = omp_get_wtime();
            Stats s = enumerate(n, 0, binom(2 * n, n));
            printf("n=%d deals=%lld sumS=%lld avg=%.6f lead_cost_frac=%.6f zeroT_frac=%.6f exception_frac=%.6f (%.1fs)\n",
                   n, s.cnt, s.sum, (double)s.sum / s.cnt, (double)s.cost / s.cnt, (double)s.zero / s.cnt,
                   (double)s.exc / s.cnt, omp_get_wtime() - t0);
            fflush(stdout);
        }
    } else if (mode == "part") {  // slice i of K (0-based) of all deals of size n
        int n = atoi(argv[2]); unsigned long long i = strtoull(argv[3], 0, 10), K = strtoull(argv[4], 0, 10);
        unsigned long long total = binom(2 * n, n);
        unsigned long long lo = (unsigned long long)((__uint128_t)total * i / K), hi = (unsigned long long)((__uint128_t)total * (i + 1) / K);
        double t0 = omp_get_wtime();
        Stats s = enumerate(n, lo, hi);
        printf("PART n=%d i=%llu K=%llu deals=%lld sumS=%lld cost=%lld zero=%lld exc=%lld secs=%.1f\n",
               n, i, K, s.cnt, s.sum, s.cost, s.zero, s.exc, omp_get_wtime() - t0);
    } else {
        int n = atoi(argv[2]);
        long long M = atoll(argv[3]);
        uint64_t seed = argc > 4 ? strtoull(argv[4], 0, 10) : 12345;
        int T = omp_get_max_threads();
        std::vector<Stats> per(T);
        double t0 = omp_get_wtime();
#pragma omp parallel
        {
            int tid = omp_get_thread_num();
            uint64_t rng = seed * 1000003ULL + tid * 7919ULL + 1;
            Solver sv(n);
            std::vector<uint8_t> owner(2 * n);
            Stats& st = per[tid];
#pragma omp for schedule(static)
            for (long long m = 0; m < M; ++m) {
                // uniform random n-subset: Fisher-Yates on owner array
                for (int q = 0; q < 2 * n; ++q) owner[q] = q < n;
                for (int q = 2 * n - 1; q > 0; --q) {
                    int j = (int)(splitmix(rng) % (uint64_t)(q + 1));
                    std::swap(owner[q], owner[j]);
                }
                bool z, x; int H = sv.H(owner.data(), z, x);
                add(st, n, H, z, x);
            }
        }
        Stats s; for (auto& p : per) { s.sum += p.sum; s.cost += p.cost; s.zero += p.zero; s.exc += p.exc; s.cnt += p.cnt; }
        double f = (double)s.cost / s.cnt;
        printf("n=%d M=%lld avgS=%.6f lead_cost_frac=%.6f +- %.6f zeroT_frac=%.6f exception_frac=%.6f (%.1fs)\n", n, s.cnt,
               (double)s.sum / s.cnt, f, sqrt(f * (1 - f) / s.cnt), (double)s.zero / s.cnt, (double)s.exc / s.cnt,
               omp_get_wtime() - t0);
    }
}
