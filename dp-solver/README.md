# DP solvers (exact S̄ₙ up to n = 23)

These solvers compute the exact average score by dynamic programming over every position. Each version below is faster than the one before it. They use the follower pruning of Lemma 2.1 (win with the lowest winning card, or play the lowest card), which `lean/Whist/LeadLemma.lean` proves for all n. They do not use Wästlund's formula, so they check `../whist.cpp` independently.

| File | Method | Reach |
|---|---|---|
| `bridge.cpp` | top-down minimax, hash-map memo | n ≤ 9 |
| `tensor_cpu.cpp`, `tensor_cuda.cu` | bottom-up table over all (L, R) pairs | n ≤ 9 |
| `flattened_cpu.cpp` | index by the union of the hands plus the leader's subset | n = 10 |
| `canonical_cpu.cpp` | relabel the remaining cards to 0…2K−1, so layer K has C(2K, K) states | n = 14 |
| **`canonical_cuda.cu`** | canonical DP on multiple GPUs: 4-bit packed layers striped over NVLink, host-RAM staging at K = 22 | **n = 23** (8× H200, about 8 min) |
| `cluster_bench_cpu.cpp`, `cluster_tensor_cuda.cu`, `benchmark.cpp` | benchmark harnesses for the stages above | — |

The 4-bit packing stores (leader's tricks − leader's cards in the upper half) + 8. That is safe only while the difference stays within [−8, 7]. The bound was measured, not proved, and the code does not check for overflow. The independent enumeration in `../whist.cpp` and `../whist_gpu.cu` matches this solver's totals exactly for every n ≤ 22. The n = 23 check is in progress (see `../results/`).

Build and run, as on PACE ICE (`Dockerfile`, `build.sbatch`, `run.sbatch`):

```
nvcc -O3 -std=c++20 -arch=sm_90 -Xcompiler -pthread canonical_cuda.cu -o canonical_cuda
./canonical_cuda 23     # solves n = 1..23; uses every visible GPU
```
