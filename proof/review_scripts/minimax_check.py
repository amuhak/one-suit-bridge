"""Independent check: own minimax vs own implementation of Wastlund Thm 8.1 + 9.1 (from the paper), n <= N.
Also S_bar_n exact."""
import sys
from functools import lru_cache
from itertools import combinations
from fractions import Fraction
from math import comb


@lru_cache(maxsize=None)
def val(bits):
    """bits: tuple over ascending ranks, 1 = player on lead. Returns leader tricks - follower tricks."""
    k = len(bits) // 2
    if k == 0:
        return 0
    L = [r for r, b in enumerate(bits) if b]
    F = [r for r, b in enumerate(bits) if not b]
    best = -10 ** 9
    for i in L:
        worst = 10 ** 9
        for j in F:
            rest = tuple(b for r, b in enumerate(bits) if r != i and r != j)
            if i > j:
                v = 1 + val(rest)
            else:
                v = -1 - val(tuple(1 - b for b in rest))
            if v < worst:
                worst = v
        if worst > best:
            best = worst
    return best


def wastlund_H(W, E):
    n = len(W)
    A = lambda i, j: 1 if W[i - 1] > E[j - 1] else -1
    if W[0] > E[-1]:
        return n, 'extW'
    if E[0] > W[-1]:
        return -n, 'extE'
    T = {}
    for k in range(-(n - 1), n):
        T[k] = sum(A(i, i + k) for i in range(1, n + 1) if 1 <= i + k <= n)
    for k in T:
        if T[k] == 0:
            return k, 'zero'
    lo = [k for k in range(-(n - 1), n - 1) if T[k] > 0 and T[k + 1] < 0]
    assert len(lo) == 1
    lo = lo[0]; hi = lo + 1
    S = lambda a, b, f: sum(f(i) for i in range(a, b + 1))
    if E[-1] > W[-1]:
        c1 = hi >= 0
        c2 = c1 and S(2, n - 1 - hi, lambda i: A(i, i + hi)) >= 0
        c3 = c2 and any(S(2 * k + 1, n - hi - 1, lambda i: A(i, i + hi)) > 0 and S(2, 2 * k, lambda i: A(i, i + lo)) > 0
                        for k in range(0, n + 2))
        return (hi, 'exc') if c3 else (lo, 'gen')
    else:
        c1 = lo <= 0
        c2 = c1 and S(2, n - 1 + lo, lambda j: A(j - lo, j)) <= 0
        c3 = c2 and any(S(2 * k + 1, n + lo - 1, lambda i: A(i - lo, i)) < 0 and S(2, 2 * k, lambda i: A(i - hi, i)) < 0
                        for k in range(0, n + 2))
        return (lo, 'exc') if c3 else (hi, 'gen')


def main():
    N = int(sys.argv[1])
    for n in range(int(sys.argv[2]) if len(sys.argv) > 2 else 1, N + 1):
        bad = 0; tot = 0; sW = 0; sE = 0; odd = 0
        for Wt in combinations(range(2 * n), n):
            Ws = set(Wt)
            W = list(Wt); E = [r for r in range(2 * n) if r not in Ws]
            bits = tuple(1 if r in Ws else 0 for r in range(2 * n))
            vW = val(bits)                      # West leads
            vE = val(tuple(1 - b for b in bits))  # East leads, East's score
            H, kind = wastlund_H(W, E)
            o = (n + H) & 1
            if vW != H - o or vE != -H - o:
                bad += 1
            tot += 1; sW += vW; sE += vE; odd += o
        print(f"n={n} deals={tot} mismatches={bad} Sbar={Fraction(sW, tot)} Sbar(East lead)={Fraction(sE, tot)} "
              f"-P_n={-Fraction(odd, tot)}", flush=True)


main()
