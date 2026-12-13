# One-suit bridge: a Lean proof that the average score tends to −1/2

Two players split the cards 1…2n, n each. The leader plays a card, the other player answers, and the higher card wins the trick and leads next. The score is the leader's tricks minus the follower's tricks under optimal play. This repo computes and proves facts about **S̄ₙ**, the average score over all C(2n, n) deals.

S̄ₙ → −1/2 is not new: Wästlund proved it with error O(n^(−1/5)) (Theorem 11.12 of the [2005 preprint](http://web.archive.org/web/20061003175743/http://www.ep.liu.se/ea/lsm/2005/003/), *Linköping Studies in Mathematics* No. 3; the asymptotics section is not in the journal version).

## Results

| Result | Status | Where |
|---|---|---|
| Wästlund's Theorems 8.1 and 9.1 (the exact value of every deal) | Proved in Lean for all n | `lean/Whist/W91/` |
| The rest of Wästlund's paper (Greedy Whist, Five-card, the normal strategy, holding up, the linear-time algorithm) and the report's Lemma 2.1 | Proved in Lean for all n | `lean/Whist/Paper/` |
| Having the lead never helps and costs at most one trick, in every deal | Proved in Lean (also Kahn–Lagarias–Witsenhausen 1987) | `lean/Whist/LeadLemma.lean` |
| S̄ₙ = −(fraction of deals where the lead costs a trick) | Proved in Lean | `lean/Whist/Averaging.lean` |
| Interlaced hands (part (e)): evens leading score 1 for odd n and 0 for even n; odds leading score 2 less | Proved in Lean for all n | `lean/Whist/Interlaced.lean` |
| Exact S̄ₙ for n ≤ 23 (8.2 × 10¹² deals at n = 23) | Computed two independent ways; all totals agree | `enumerate/`, `dp-solver/`, `results/` |
| 𝐇 = Wästlund's H̲, the path encoding, and the decomposition (★) behind the limit proof | Proved in Lean for all n, including S̄ₙ = −#{n+H odd}/C(2n,n) | `lean/Whist/{Bridge,Median,Decomposition}.lean` |
| **S̄ₙ → −1/2** (Wästlund 2005, Thm 11.12) | Proved in Lean (`Whist.Limit.limit_half`), by a different argument | `lean/Whist/Limit/`, `proof/limit.md`, `proof/L6.md` |
| \|S̄ₙ + ½\| = O(n^(−1/4)), improving Wästlund's O(n^(−1/5)) | Proved on paper | `proof/limit.md`, `proof/L6.md` |
| S̄ₙ = −1/2 + 1/(2√(πn)) + O(1/n) | Conjecture; numerics agree to 3 digits | `proof/limit.md` §8–9 |

Wästlund's theorems are reproved in Lean (`lean/Whist/W91/`): J. Wästlund, *A solution of two-person single-suit whist*, Electron. J. Combin. 12 (2005) #R43, [doi:10.37236/1940](https://doi.org/10.37236/1940). We checked them against brute-force minimax on every deal with n ≤ 10.

## Layout

| Folder | Contents |
|---|---|
| `proof/` | The written proof: `limit.md` (main argument) and `L6.md` (the local-time lemma). Scripts that check each lemma numerically, their output in `data/`, and independent referee reports in `reviews/`. |
| `lean/` | Lean 4 formalization. `lean/README.md` lists the theorems and how to check them. |
| `enumerate/` | Exact S̄ₙ by running Wästlund's formula on every deal. `wastlund.py` is the readable reference (tested against brute-force minimax by `test_wastlund.py`); `whist.cpp` (CPU) and `whist_gpu.cu` (CUDA) are the fast versions; `cluster/` has the SLURM scripts used on Georgia Tech's PACE cluster. |
| `dp-solver/` | The dynamic-programming solvers that first computed S̄ₙ up to n = 23. They don't use Wästlund's formula, so they check `enumerate/` independently. |
| `results/` | Output of the n ≤ 23 runs. |

Build:

```
g++ -O3 -fopenmp -std=c++20 enumerate/whist.cpp -o whist        # ./whist exact N | part n i K | sample n M seed
nvcc -O3 -std=c++17 -arch=sm_86 enumerate/whist_gpu.cu -o whist_gpu
cd lean && lake exe cache get && lake build
```

## Author

amuhak. AI assistance (Claude) was used for code, proofs and the Lean formalization. Every claim above was checked as described in the linked files.

MIT License.
