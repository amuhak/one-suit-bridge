// Statistics for the proof in limit.md.
//   mc sample n M seed : M uniform deals of size n
//   mc exact n         : all C(2n,n) deals (n <= 17)
// Build: g++ -O3 -march=native -fopenmp -std=c++20 mc.cpp -o mc.exe ; run with OMP_NUM_THREADS=8.
//
// Per deal X (bridge: rank r -> +1 if East, -1 if West) we record
//   plain : cost=[n+H odd] (H from Wastlund 8.1/9.1, same code as ../enumerate/whist.cpp), zero case, exception,
//           a=[West has ace], Hb (bridge median level), check Hb == Wastlund H_lo, check exceptions
//           are near zero, D_Hb, decomposition  1/2-P = E[g]/2 + P(Z, West ace) + P(exc,gen cost)-P(exc,gen no cost)
//   rot   : rotation averages (exact conditional expectations over the 2n cyclic rotations of X)
//           g   = (1/2n) sum_c (-1)^{V(c)} (D_{c-1}-D_c)        E g  = E(-1)^{n+Hb+a}
//           zw  = (1/2n) sum_{c:V(c)=0} D_c                     E zw = P(Z and West ace)
//           zf  = (1/2n) sum_{c:V(c)=0} L_c                     E zf = P(Z)
//           inv = (1/2n) sum_c L_c/(2 D_{G(c)}-1)               E inv = E 1/(2 D_Hb - 1)
//           tv  = (1/2n) sum_c |D_c-D_{c-1}|                    E tv = delta_n
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <algorithm>
#include <cmath>
#include <omp.h>

struct Solver {  // verbatim logic of ../enumerate/whist.cpp
    int n;
    std::vector<int> e, P, hist;
    int lo_out = 0;
    explicit Solver(int n) : n(n), e(n + 2), P(n + 2), hist(2 * n + 3) {}
    inline int A(int i, int j) const { return j <= e[i] ? 1 : -1; }
    int H(const uint8_t* owner, bool& zero, bool& exc) {
        zero = exc = false;
        int wi = 0, below = 0;
        for (int r = 0; r < 2 * n; ++r) { if (owner[r]) e[++wi] = below; else ++below; }
        if (e[1] == n) { lo_out = n; return n; }
        if (e[n] == 0) { lo_out = -n; return -n; }
        std::fill(hist.begin(), hist.end(), 0);
        for (int i = 1; i <= n; ++i) ++hist[e[i] - i + n];
        int lo = 0, hi = 0, ge = 0; bool found = false;
        for (int k = n - 1; k >= -n + 1 && !found; --k) {
            ge += hist[k + n];
            int Pk = ge - (k < 0 ? -k : 0);
            int Tk = 2 * Pk - (n - (k < 0 ? -k : k));
            if (Tk == 0) { zero = true; lo_out = k; return k; }
            if (Tk > 0) { lo = k; hi = k + 1; found = true; }
        }
        lo_out = lo;
        bool eastAce = !owner[2 * n - 1];
        if (eastAce) {
            if (hi < 0) return lo;
            int s2 = 0;
            for (int i = 2; i <= n - 1 - hi; ++i) s2 += A(i, i + hi);
            if (s2 < 0) return lo;
            int top = n - hi - 1, suf = 0;
            for (int i = top; i >= 2; --i) { suf += A(i, i + hi); P[i] = suf; }
            int pre = 0;
            for (int m = 2; 2 * (m / 2) + 1 <= top; ++m) {
                pre += A(m, m + lo);
                if (m % 2 == 0 && pre > 0 && P[m + 1] > 0) { exc = true; return hi; }
            }
            return lo;
        } else {
            if (lo > 0) return hi;
            int s2 = 0;
            for (int c = 2; c <= n + lo - 1; ++c) s2 += A(c - lo, c);
            if (s2 > 0) return hi;
            int top = n + lo - 1, suf = 0;
            for (int c = top; c >= 2; --c) { suf += A(c - lo, c); P[c] = suf; }
            int pre = 0;
            for (int m = 2; 2 * (m / 2) + 1 <= top; ++m) {
                pre += A(m - hi, m);
                if (m % 2 == 0 && pre < 0 && P[m + 1] < 0) { exc = true; return lo; }
            }
            return hi;
        }
    }
};

enum { CNT, COST, ZERO, EXC, ZW, EXCGC, EXCGN, GENC, BADH, BADEXC, NI };
enum { G, G2, ZWr, ZWr2, ZF, INV, TV, Y, Y2, JINV, JX, JX2, PL2, ND };
struct Acc { long long i[NI] = {}; double d[ND] = {}; };

struct Bridge {
    int n, off;
    std::vector<int> D, T, Gc;
    explicit Bridge(int n) : n(n), off(n + 2), D(2 * n + 6), T(2 * n + 6), Gc(2 * n + 6) {}
    void run(const uint8_t* owner, Solver& sv, Acc& A) {
        std::fill(D.begin(), D.end(), 0);
        int x = 0, m = 0, M = 0;
        for (int r = 0; r < 2 * n; ++r) {
            if (owner[r]) { --x; ++D[x + off]; } else ++x;
            m = std::min(m, x); M = std::max(M, x);
        }
        // T_k = 2 N_k - n + k on [m, M]
        int N = 0;
        for (int k = M; k >= m; --k) { N += D[k + off]; T[k + off] = 2 * N - n + k; }
        int Hb = m;
        for (int k = M; k >= m; --k) if (T[k + off] >= 0) { Hb = k; break; }
        bool zero, exc;
        int H = sv.H(owner, zero, exc);
        int a = owner[2 * n - 1] ? 1 : 0;
        int cost = (n + H) & 1, gc = (n + Hb + a) & 1;
        bool Z = (T[Hb + off] == 0);
        A.i[CNT]++; A.i[COST] += cost; A.i[ZERO] += zero; A.i[EXC] += exc; A.i[GENC] += gc;
        if (Hb != sv.lo_out) A.i[BADH]++;
        if (Z) A.i[ZW] += a;
        if (exc) {
            if (gc) A.i[EXCGC]++; else A.i[EXCGN]++;
            bool near = a ? (T[Hb + off] == 1 || T[Hb + off] == 2) : (T[Hb + 1 + off] == -1 || T[Hb + 1 + off] == -2);
            if (!near) A.i[BADEXC]++;
        }
        // D at the median level vs chi_3 (Jeulin): D_Hb ~ sqrt(n/2) chi_3
        if (D[Hb + off] > 0) {
            double s = D[Hb + off] / std::sqrt(n / 2.0);
            A.d[JINV] += 1.0 / s; A.d[JX] += s; A.d[JX2] += s * s;
        }
        // rotation averages
        long long g = 0, zw = 0, zf = 0, tv = 0; double inv = 0;
        int j = M;
        for (int c = m; c <= M + 1; ++c) tv += std::abs(D[c + off] - D[c - 1 + off]);
        for (int c = m; c <= M; ++c) {
            while (T[j + off] < c) --j;  // G(c) = max{j in [m,M]: T_j >= c}
            int V = T[j + off] - c;
            int Dc = D[c + off], Dm = D[c - 1 + off], L = Dc + Dm;
            g += (V & 1 ? -1 : 1) * (Dm - Dc);
            if (V == 0) { zw += Dc; zf += L; }
            if (D[j + off] > 0) inv += (double)L / (2 * D[j + off] - 1);
        }
        double inv2n = 1.0 / (2 * n);
        double gd = g * inv2n, zwd = zw * inv2n;
        double y = gd / 2 + zwd + (exc ? (gc ? 1 : -1) : 0);
        A.d[G] += gd; A.d[G2] += gd * gd; A.d[ZWr] += zwd; A.d[ZWr2] += zwd * zwd;
        A.d[ZF] += zf * inv2n; A.d[INV] += inv * inv2n; A.d[TV] += tv * inv2n;
        A.d[Y] += y; A.d[Y2] += y * y;
        double pl = 0.5 - cost;
        A.d[PL2] += pl * pl;
    }
};

static inline uint64_t splitmix(uint64_t& x) {
    uint64_t z = (x += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static void report(int n, const Acc& s, double secs) {
    double c = (double)s.i[CNT], rn = std::sqrt((double)n);
    auto se = [&](double sum, double sum2) { double mu = sum / c; return std::sqrt(std::max(0.0, sum2 / c - mu * mu) / c); };
    double P = s.i[COST] / c;
    double y = s.d[Y] / c, ySE = se(s.d[Y], s.d[Y2]);
    printf("n=%d deals=%lld (%.1fs)\n", n, s.i[CNT], secs);
    printf("  P_n=%.6f +- %.6f   (1/2-P)*sqrt(n)=%.4f +- %.4f\n", P, std::sqrt(P * (1 - P) / c), (0.5 - P) * rn,
           std::sqrt(P * (1 - P) / c) * rn);
    printf("  reduced estimator: (1/2-P)*sqrt(n)=%.4f +- %.4f\n", y * rn, ySE * rn);
    printf("  sqrt(n)*: E g/2=%.4f+-%.4f  P(Z,W)=%.4f(rot %.4f)  excnet=%.4f  P(Z)=%.4f(rot %.4f)  P(exc)=%.4f  "
           "E1/(2D-1)=%.4f\n",
           rn * s.d[G] / c / 2, rn * se(s.d[G], s.d[G2]) / 2, rn * s.i[ZW] / c, rn * s.d[ZWr] / c,
           rn * (s.i[EXCGC] - s.i[EXCGN]) / c, rn * (s.i[ZERO] + 0.0) / c, rn * s.d[ZF] / c, rn * s.i[EXC] / c,
           rn * s.d[INV] / c);
    printf("  n^(1/4)*delta_n=%.4f   generic-cost frac=%.6f   Hb!=lo: %lld   exc not near zero: %lld\n",
           std::pow(n, 0.25) * s.d[TV] / c, s.i[GENC] / c, s.i[BADH], s.i[BADEXC]);
    printf("  D_Hb/sqrt(n/2): E1/x=%.4f (chi3: 0.7979)  Ex=%.4f (1.5958)  Ex^2=%.4f (3)\n", s.d[JINV] / c, s.d[JX] / c,
           s.d[JX2] / c);
    fflush(stdout);
}

static unsigned long long binom(int a, int b) {
    if (b < 0 || b > a) return 0;
    unsigned long long r = 1;
    for (int i = 1; i <= b; ++i) r = r * (a - b + i) / i;
    return r;
}

int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: mc sample n M seed | mc exact n\n"); return 1; }
    std::string mode = argv[1];
    int n = atoi(argv[2]);
    int T = omp_get_max_threads();
    std::vector<Acc> per(T);
    double t0 = omp_get_wtime();
    if (mode == "exact") {
        unsigned long long total = binom(2 * n, n);
        unsigned long long chunks = std::max<unsigned long long>(1, std::min<unsigned long long>(total, 4096ULL * T));
#pragma omp parallel
        {
            Solver sv(n); Bridge br(n);
            std::vector<uint8_t> owner(2 * n);
            Acc& st = per[omp_get_thread_num()];
#pragma omp for schedule(dynamic, 1)
            for (long long ch = 0; ch < (long long)chunks; ++ch) {
                unsigned long long a = total * ch / chunks, b = total * (ch + 1) / chunks;
                if (a == b) continue;
                uint64_t w = 0; unsigned long long r = a;
                for (int k = n; k >= 1; --k) {
                    int p = k - 1;
                    while (binom(p + 1, k) <= r) ++p;
                    r -= binom(p, k); w |= 1ULL << p;
                }
                for (unsigned long long idx = a; idx < b; ++idx) {
                    for (int q = 0; q < 2 * n; ++q) owner[q] = (w >> q) & 1;
                    br.run(owner.data(), sv, st);
                    uint64_t cc = w & (0 - w), rr = w + cc;
                    w = (((rr ^ w) >> 2) / cc) | rr;
                }
            }
        }
    } else {
        long long M = atoll(argv[3]);
        uint64_t seed = argc > 4 ? strtoull(argv[4], 0, 10) : 12345;
#pragma omp parallel
        {
            int tid = omp_get_thread_num();
            uint64_t rng = seed * 1000003ULL + tid * 7919ULL + 1;
            for (int i = 0; i < 4; ++i) splitmix(rng);
            Solver sv(n); Bridge br(n);
            std::vector<uint8_t> owner(2 * n);
            Acc& st = per[tid];
#pragma omp for schedule(static)
            for (long long it = 0; it < M; ++it) {
                for (int q = 0; q < 2 * n; ++q) owner[q] = q < n;
                for (int q = 2 * n - 1; q > 0; --q) {
                    int j = (int)(splitmix(rng) % (uint64_t)(q + 1));
                    std::swap(owner[q], owner[j]);
                }
                br.run(owner.data(), sv, st);
            }
        }
    }
    Acc s;
    for (auto& p : per) { for (int k = 0; k < NI; ++k) s.i[k] += p.i[k]; for (int k = 0; k < ND; ++k) s.d[k] += p.d[k]; }
    report(n, s, omp_get_wtime() - t0);
}
