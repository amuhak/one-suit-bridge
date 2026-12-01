# One-suit bridge: the average score tends to −1/2

Two players split the cards 1…2n, n each. The leader plays a card, the other player answers, and the higher card wins the trick and leads next. The score is the leader's tricks minus the follower's tricks under optimal play. This repo computes and proves facts about **S̄ₙ**, the average score over all C(2n, n) deals.

## Results

| Result | Status | Where |
|---|---|---|
| Having the lead never helps and costs at most one trick, in every deal | Proved in Lean (also Kahn–Lagarias–Witsenhausen 1987) | `lean/Whist/LeadLemma.lean` |
| S̄ₙ = −(fraction of deals where the lead costs a trick) | Proved in Lean | `lean/Whist/Averaging.lean` |
| Exact S̄ₙ for n ≤ 23 (8.2 × 10¹² deals at n = 23) | Computed two independent ways; all totals agree | `whist.cpp`, `whist_gpu.cu`, `results/` |
| 𝐇 = Wästlund's H̲, the path encoding, and the decomposition (★) behind the limit proof | Proved in Lean for all n; S̄ₙ = −#{n+H odd}/C(2n,n) assumes Wästlund's theorems, which are checked in Lean for n ≤ 6 | `lean/Whist/{Bridge,Median,Decomposition}.lean` |
| **S̄ₙ → −1/2**, with \|S̄ₙ + ½\| = O(n^(−1/4)) | Proved on paper, given Wästlund's Theorems 8.1 and 9.1 | `proof/limit.md`, `proof/L6.md` |
| S̄ₙ = −1/2 + 1/(2√(πn)) + O(1/n) | Conjecture; numerics agree to 3 digits | `proof/limit.md` §8–9 |

Wästlund's theorems are cited, not reproved: J. Wästlund, *A solution of two-person single-suit whist*, Electron. J. Combin. 12 (2005) #R43, [doi:10.37236/1940](https://doi.org/10.37236/1940). We checked them against brute-force minimax on every deal with n ≤ 10.

## Layout

- `lean/`: Lean 4 formalization. See `lean/README.md` for the theorem list and the commands to check it.
- `proof/`: the written proof (`limit.md`, `L6.md`), referee reviews (`review*.md`), and the scripts that check every lemma numerically.
- `wastlund.py`, `test_wastlund.py`: Wästlund's value formula, tested against an exact minimax solver.
- `whist.cpp`: O(n)-per-deal solver; full enumeration (`exact N`, `part n i K`) and Monte Carlo (`sample n M seed`). Build with `g++ -O3 -fopenmp -std=c++20 whist.cpp -o whist`.
- `whist_gpu.cu`: CUDA port of `whist.cpp`. Build with `nvcc -O3 -std=c++17 -arch=sm_86 whist_gpu.cu -o whist_gpu`.
- `dp-solver/`: the dynamic-programming solvers that first computed S̄ₙ up to n = 23 on 8× H200. They don't use Wästlund's formula, so they check `whist.cpp` independently.
- `cluster/`: SLURM scripts used on Georgia Tech's PACE ICE cluster.

## Author

amuhak. AI assistance (Claude) was used for code, proofs and the Lean formalization. Every claim above was checked as described in the linked files.

MIT License.
