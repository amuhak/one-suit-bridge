"""Check wastlund.score_on_lead against an exact minimax DP on every deal up to N."""
import sys
from itertools import combinations
from wastlund import score_on_lead


def remove2(w, i, j):  # i < j: delete bit positions i and j
    lo = w & ((1 << i) - 1)
    mid = (w >> (i + 1)) & ((1 << (j - i - 1)) - 1)
    return lo | (mid << i) | ((w >> (j + 1)) << (j - 1))


def exact_layers(N):
    """T[k][w]: optimal leader score, w = bitmask of leader's cards among ranks 0..2k-1.
    Full minimax over every follower reply (no pruning lemma)."""
    prev = {0: 0}
    for k in range(1, N + 1):
        m = 2 * k
        cur = {}
        for Lc in combinations(range(m), k):
            w = sum(1 << c for c in Lc)
            F = [p for p in range(m) if not w >> p & 1]
            best = -99
            for i in Lc:
                worst = 99
                for j in F:
                    w2 = remove2(w, min(i, j), max(i, j))
                    v = 1 + prev[w2] if i > j else -1 - prev[((1 << (m - 2)) - 1) ^ w2]
                    worst = min(worst, v)
                best = max(best, worst)
            cur[w] = best
        yield k, cur
        prev = cur


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    for k, T in exact_layers(N):
        bad = [w for w in T if score_on_lead(w, k) != T[w]]
        print(f"n={k}: {len(T)} deals, mismatches={len(bad)}" + (f"  e.g. w={bad[0]:0{2*k}b}" if bad else ""))
