// GPU port of whist.cpp: single-suit whist value via Wästlund (2005) Thm 8.1 + 9.1, O(n) per deal.
//   whist_gpu exact N      : all deals for n = 1..N
//   whist_gpu part n i K   : slice i (0-based) of K of all deals of size n
// Leader (West, on lead) holds the set bits of w; rank 0 = lowest card. S = 2*floor((n+H)/2) - n.
// Output matches whist.cpp (same counters: sumS, lead-cost, zero-T, exception).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <cuda_runtime.h>

#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { \
    fprintf(stderr, "CUDA %s at %s:%d\n", cudaGetErrorString(e_), __FILE__, __LINE__); exit(1); } } while (0)

typedef unsigned long long ull;
__constant__ ull cB[65][33];  // cB[a][b] = C(a, b), b <= 32
static ull hB[65][33];

struct Acc { ull sum, cost, zero, exc; };  // sum is two's-complement signed

__device__ __forceinline__ int Hval(ull w, int n, int& zero, int& exc) {
    int e[33];  // e[i]: # follower cards below the i-th leader card (1-based)
    zero = exc = 0;
    {
        ull m = w; int i = 0;
        while (m) { int pos = __ffsll((long long)m) - 1; m &= m - 1; ++i; e[i] = pos - (i - 1); }
    }
    if (e[1] == n) return n;
    if (e[n] == 0) return -n;
    unsigned char hist[66];
    for (int q = 0; q < 2 * n; ++q) hist[q] = 0;
    for (int i = 1; i <= n; ++i) ++hist[e[i] - i + n];
    int lo = 0, hi = 0, ge = 0;
    for (int k = n - 1; k >= -n + 1; --k) {
        ge += hist[k + n];
        int Pk = ge - (k < 0 ? -k : 0);
        int Tk = 2 * Pk - (n - (k < 0 ? -k : k));
        if (Tk == 0) { zero = 1; return k; }
        if (Tk > 0) { lo = k; hi = k + 1; break; }
    }
#define A(i, j) ((j) <= e[i] ? 1 : -1)
    int S[33];
    bool eastAce = !((w >> (2 * n - 1)) & 1ULL);
    if (eastAce) {
        if (hi < 0) return lo;
        int s2 = 0;
        for (int i = 2; i <= n - 1 - hi; ++i) s2 += A(i, i + hi);
        if (s2 < 0) return lo;
        int top = n - hi - 1, suf = 0;
        for (int i = top; i >= 2; --i) { suf += A(i, i + hi); S[i] = suf; }
        int pre = 0;
        for (int m = 2; 2 * (m / 2) + 1 <= top; ++m) {
            pre += A(m, m + lo);
            if (!(m & 1) && pre > 0 && S[m + 1] > 0) { exc = 1; return hi; }
        }
        return lo;
    } else {
        if (lo > 0) return hi;
        int s2 = 0;
        for (int c = 2; c <= n + lo - 1; ++c) s2 += A(c - lo, c);
        if (s2 > 0) return hi;
        int top = n + lo - 1, suf = 0;
        for (int c = top; c >= 2; --c) { suf += A(c - lo, c); S[c] = suf; }
        int pre = 0;
        for (int m = 2; 2 * (m / 2) + 1 <= top; ++m) {
            pre += A(m - hi, m);
            if (!(m & 1) && pre < 0 && S[m + 1] < 0) { exc = 1; return lo; }
        }
        return hi;
    }
#undef A
}

// Each thread handles `items` consecutive colex ranks starting at base + tid*items, clipped to end.
__global__ void kern(int n, ull base, ull end, int items, Acc* out) {
    ull tid = (ull)blockIdx.x * blockDim.x + threadIdx.x;
    ull a = base + tid * (ull)items;
    long long sum = 0; ull cost = 0, zero = 0, exc = 0;
    if (a < end) {
        ull b = a + items < end ? a + items : end;
        // unrank a in colex order
        ull w = 0, r = a;
        for (int k = n; k >= 1; --k) {
            int p = k - 1;
            while (cB[p + 1][k] <= r) ++p;
            r -= cB[p][k]; w |= 1ULL << p;
        }
        for (ull idx = a; idx < b; ++idx) {
            int z, x;
            int H = Hval(w, n, z, x);
            int odd = (n + H) & 1;
            sum += 2 * ((n + H) >> 1) - n;
            cost += odd; zero += z; exc += x;
            ull c = w & (0ULL - w), rr = w + c;  // Gosper's hack, division by power of two -> shift
            w = rr | (((rr ^ w) >> 2) >> (__ffsll((long long)c) - 1));
        }
    }
    // warp reduce, one atomic per warp
    for (int off = 16; off; off >>= 1) {
        sum += __shfl_down_sync(0xffffffff, sum, off);
        cost += __shfl_down_sync(0xffffffff, cost, off);
        zero += __shfl_down_sync(0xffffffff, zero, off);
        exc += __shfl_down_sync(0xffffffff, exc, off);
    }
    if ((threadIdx.x & 31) == 0) {
        atomicAdd(&out->sum, (ull)sum); atomicAdd(&out->cost, cost);
        atomicAdd(&out->zero, zero); atomicAdd(&out->exc, exc);
    }
}

struct Res { long long sum; ull cost, zero, exc, cnt; double secs; };

static Res run(int n, ull lo, ull hi, Acc* dacc) {
    const int threads = 256, items = 64;
    const ull blocks = 8192;
    const ull perLaunch = blocks * threads * items;  // ~1.3e8 deals per launch keeps kernels short (WDDM)
    CK(cudaMemset(dacc, 0, sizeof(Acc)));
    cudaEvent_t t0, t1; cudaEventCreate(&t0); cudaEventCreate(&t1);
    cudaEventRecord(t0);
    for (ull base = lo; base < hi; base += perLaunch) {
        ull cnt = hi - base < perLaunch ? hi - base : perLaunch;
        ull nb = (cnt + (ull)threads * items - 1) / ((ull)threads * items);
        kern<<<(unsigned)nb, threads>>>(n, base, base + cnt, items, dacc);
    }
    CK(cudaGetLastError());
    cudaEventRecord(t1); CK(cudaEventSynchronize(t1));
    float ms; cudaEventElapsedTime(&ms, t0, t1);
    Acc h; CK(cudaMemcpy(&h, dacc, sizeof(Acc), cudaMemcpyDeviceToHost));
    return { (long long)h.sum, h.cost, h.zero, h.exc, hi - lo, ms / 1000.0 };
}

int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: whist_gpu exact N | whist_gpu part n i K\n"); return 1; }
    for (int a = 0; a <= 64; ++a) for (int b = 0; b <= 32; ++b) {
        if (b > a) { hB[a][b] = 0; continue; }
        ull r = 1; for (int i = 1; i <= b; ++i) r = r * (a - b + i) / i; hB[a][b] = r;
    }
    CK(cudaMemcpyToSymbol(cB, hB, sizeof(hB)));
    cudaDeviceProp prop; CK(cudaGetDeviceProperties(&prop, 0));
    fprintf(stderr, "GPU: %s\n", prop.name);
    Acc* dacc; CK(cudaMalloc(&dacc, sizeof(Acc)));
    std::string mode = argv[1];
    if (mode == "exact") {
        int N = atoi(argv[2]);
        for (int n = 1; n <= N; ++n) {
            Res r = run(n, 0, hB[2 * n][n], dacc);
            printf("n=%d deals=%llu sumS=%lld avg=%.6f lead_cost_frac=%.6f zeroT_frac=%.6f exception_frac=%.6f (%.2fs, %.3g deals/s)\n",
                   n, r.cnt, r.sum, (double)r.sum / r.cnt, (double)r.cost / r.cnt, (double)r.zero / r.cnt,
                   (double)r.exc / r.cnt, r.secs, r.cnt / r.secs);
            fflush(stdout);
        }
    } else if (mode == "part") {
        int n = atoi(argv[2]); ull i = strtoull(argv[3], 0, 10), K = strtoull(argv[4], 0, 10);
        ull total = hB[2 * n][n];
        // floor(total*j/K) without 128-bit ints; matches whist.cpp's slicing exactly
        auto cut = [&](ull j) { return (total / K) * j + (total % K) * j / K; };
        ull lo = cut(i), hi = cut(i + 1);
        Res r = run(n, lo, hi, dacc);
        printf("PART n=%d i=%llu K=%llu deals=%llu sumS=%lld cost=%llu zero=%llu exc=%llu secs=%.1f\n",
               n, i, K, r.cnt, r.sum, r.cost, r.zero, r.exc, r.secs);
    }
    return 0;
}
