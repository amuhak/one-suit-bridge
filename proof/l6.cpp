// L6 checks.  Modes:
//   l6 enum n           : all C(2n,n) bridges, histogram of D_Hb (exact counts), vs formula (Thm B)
//   l6 formula n dmax   : P(D_Hb = d) from Thm B in long double (lgamma), d=1..dmax
//   l6 sample n M seed  : Monte Carlo histogram of D_Hb, d=0..10
// Definitions (limit.md s0-2): xi_r = +-1, X bridge, D_c = #down-steps ending at c,
// N_k = sum_{c>=k} D_c, T_k = 2N_k - n + k, Hb = max{k in [m,M] : T_k >= 0}.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <vector>
#include <cstring>
#include <omp.h>
typedef unsigned __int128 u128;
typedef long double ld;

static int DHb(const int8_t* xi, int n, std::vector<int>& D) {  // returns D_Hb (0 if Hb = M)
    int off = n;  // level c stored at c+off
    std::fill(D.begin(), D.end(), 0);
    int x = 0, m = 0, M = 0;
    for (int r = 0; r < 2 * n; ++r) {
        x += xi[r];
        if (xi[r] < 0) ++D[x + off];
        if (x < m) m = x;
        if (x > M) M = x;
    }
    // T_k for k from M down to m: N_k accumulates
    long N = 0;
    int Hb = -999999;
    for (int k = M; k >= m; --k) {
        N += D[k + off];
        long T = 2 * N - n + k;
        if (T >= 0) { Hb = k; break; }
    }
    if (Hb == -999999) { fprintf(stderr, "no Hb?\n"); exit(1); }
    return D[Hb + off];
}

// ---------- exact formula (Thm B) ----------
static u128 binom128(int a, int b) {
    if (b < 0 || b > a) return 0;
    if (b > a - b) b = a - b;
    u128 r = 1;
    for (int i = 1; i <= b; ++i) r = r * (a - b + i) / i;
    return r;
}
static u128 cat128(int k, int j) {  // # k-tuples of Dyck paths, total semilength j
    if (j < 0) return 0;
    if (j == 0) return 1;
    return binom128(2 * j + k, j) * k / (2 * j + k);
}
static u128 formula128(int n, int d) {
    u128 s = 0;
    for (int U = 0; U <= n - d; ++U) {
        int V = n - d - U, A = 2 * U + 2 * d;
        for (int y = 0; y <= V; ++y) {
            int t = A - n + y;
            if (t >= 0 && t <= 2 * d - 2) s += cat128(d, U) * cat128(d + 1 + 2 * y, V - y);
        }
        for (int y = 0; y <= U; ++y) {
            int t = A - n - 1 - y;
            if (t >= 0 && t <= 2 * d - 2) s += cat128(d, V) * cat128(d + 1 + 2 * y, U - y);
        }
    }
    return s;
}
static ld lbin(int a, int b) { return lgammal(a + 1.0L) - lgammal(b + 1.0L) - lgammal(a - b + 1.0L); }
static ld lcat(int k, int j) { return logl((ld)k / (2 * j + k)) + lbin(2 * j + k, j); }
static ld formulaP(int n, int d) {  // P(D_Hb = d), d >= 1
    ld l0 = lbin(2 * n, n), s = 0;
    for (int U = 0; U <= n - d; ++U) {
        int V = n - d - U, A = 2 * U + 2 * d;
        // lower: y in [n-A, n-A+2d-2], y>=0, y<=V
        for (int y = std::max(0, n - A); y <= std::min(V, n - A + 2 * d - 2); ++y)
            s += expl(lcat(d, U) + lcat(d + 1 + 2 * y, V - y) - l0);
        // upper: y in [A-n-1-(2d-2), A-n-1], y>=0, y<=U
        for (int y = std::max(0, A - n - 1 - (2 * d - 2)); y <= std::min(U, A - n - 1); ++y)
            s += expl(lcat(d, V) + lcat(d + 1 + 2 * y, U - y) - l0);
    }
    return s;
}

static inline uint64_t splitmix(uint64_t& s) {
    uint64_t z = (s += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
struct Xo {
    uint64_t s[4];
    explicit Xo(uint64_t seed) { for (auto& x : s) x = splitmix(seed); }
    static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
    inline uint64_t next() {
        uint64_t r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
        s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 45);
        return r;
    }
    inline uint32_t below(uint32_t b) { return (uint32_t)(((next() >> 32) * (uint64_t)b) >> 32); }
};

int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 1; }
    int n = atoi(argv[2]);
    if (!strcmp(argv[1], "enum")) {
        int L = 2 * n;
        std::vector<unsigned long long> tot(n + 2, 0);
        // enumerate by first-set index splitting: iterate all masks with n bits via Gosper, parallel over chunks of high bits
        int hb = std::min(L, 10);  // top hb bits fixed per task
        #pragma omp parallel
        {
            std::vector<unsigned long long> h(n + 2, 0);
            std::vector<int> D(2 * n + 3);
            int8_t xi[64];
            #pragma omp for schedule(dynamic)
            for (int top = 0; top < (1 << hb); ++top) {
                int ct = __builtin_popcount(top), rest = L - hb, need = n - ct;
                if (need < 0 || need > rest) continue;
                uint64_t lo = need == 0 ? 0 : ((1ULL << need) - 1);
                while (true) {
                    uint64_t mask = ((uint64_t)top << rest) | lo;
                    for (int r = 0; r < L; ++r) xi[r] = (mask >> r & 1) ? 1 : -1;
                    h[DHb(xi, n, D)]++;
                    if (need == 0 || need == rest) break;
                    uint64_t c = lo & -lo, r2 = lo + c;
                    lo = (((r2 ^ lo) >> 2) / c) | r2;
                    if (lo >> rest) break;
                }
            }
            #pragma omp critical
            for (int d = 0; d <= n + 1; ++d) tot[d] += h[d];
        }
        u128 C = binom128(2 * n, n), sum = tot[0];
        printf("n=%d C(2n,n)=%llu  count(D_Hb=0)=%llu\n", n, (unsigned long long)C, tot[0]);
        int bad = 0;
        for (int d = 1; d <= n; ++d) {
            u128 f = formula128(n, d);
            sum += tot[d];
            if (tot[d] || f) printf("  d=%2d enum=%12llu formula=%12llu %s\n", d, tot[d], (unsigned long long)f, (u128)tot[d] == f ? "ok" : "MISMATCH");
            if ((u128)tot[d] != f) ++bad;
        }
        printf("  total=%llu  mismatches=%d\n", (unsigned long long)sum, bad);
    } else if (!strcmp(argv[1], "formula")) {
        int dmax = atoi(argv[3]);
        ld cum = 0;
        for (int d = 1; d <= dmax; ++d) {
            ld p = formulaP(n, d);
            cum += p;
            ld lead = 4.0L / sqrtl(M_PI) * d * (d - 0.5L) / powl(n, 1.5L);
            printf("n=%d d=%d P=%.6Le  n^1.5*P=%.6Lf  lead(4/sqrtpi d(d-1/2))=%.6Lf  cumP(D<=d)=%.6Le n^1.5*cum=%.6Lf\n",
                   n, d, p, p * powl(n, 1.5L), lead * powl(n, 1.5L), cum, cum * powl(n, 1.5L));
        }
    } else if (!strcmp(argv[1], "sample")) {
        long long Ms = atoll(argv[3]);
        uint64_t seed = strtoull(argv[4], 0, 10);
        const int DM = 12;
        std::vector<long long> tot(DM + 1, 0);
        #pragma omp parallel
        {
            Xo rng(seed * 1000003ULL + omp_get_thread_num() * 7919ULL + 17);
            std::vector<long long> h(DM + 1, 0);
            std::vector<int> D(2 * n + 3);
            std::vector<int8_t> xi(2 * n);
            #pragma omp for schedule(static)
            for (long long it = 0; it < Ms; ++it) {
                for (int r = 0; r < 2 * n; ++r) xi[r] = r < n ? 1 : -1;
                for (int r = 2 * n - 1; r > 0; --r) { int j = rng.below(r + 1); int8_t t = xi[r]; xi[r] = xi[j]; xi[j] = t; }
                int d = DHb(xi.data(), n, D);
                if (d <= DM) h[d]++;
            }
            #pragma omp critical
            for (int d = 0; d <= DM; ++d) tot[d] += h[d];
        }
        long long cum = 0;
        for (int d = 0; d <= DM; ++d) {
            cum += tot[d];
            ld p = (ld)cum / Ms, se = sqrtl(p * (1 - p) / Ms);
            ld pf = 0; for (int e = 1; e <= d; ++e) pf += formulaP(n, e);
            pf += expl(-lbin(2 * n, n));
            printf("n=%d M=%lld K=%d  MC P(D<=K)=%.4Le +- %.1Le   formula=%.4Le\n", n, Ms, d, p, se, pf);
        }
    }
    return 0;
}
