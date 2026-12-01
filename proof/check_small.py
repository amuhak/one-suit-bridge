"""Exact checks for small n (all C(2n,n) deals).

1. Wastlund Thm 8.1 + 9.1 (wastlund.compute_H) vs full minimax, BOTH leads:
   value(West leads) = H - odd,  value(East leads, East's score) = -H - odd,  odd = [n+H odd].
2. S_bar_n = -P_n as exact fractions.
3. Bridge encoding: T_k = 2N_k - n + k; Hb := max{k in [m,M] : T_k >= 0} equals Wastlund's H_lo
   (zero case: the zero index; extremes: +-n).
4. Every Thm 9.1 exception has T_{H_hi} in {-1,-2} (East ace) or T_{H_lo} in {1,2} (West ace).
5. Rotation identities (Lemma 3, Lemma 5) hold exactly, and the decomposition of 1/2 - P_n.
Usage: python check_small.py [N]   (N <= 9; 9 takes a few minutes)
"""
import sys
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "enumerate"))
from wastlund import compute_H, hands  # noqa: E402


def remove2(w, i, j):
    lo = w & ((1 << i) - 1)
    mid = (w >> (i + 1)) & ((1 << (j - i - 1)) - 1)
    return lo | (mid << i) | ((w >> (j + 1)) << (j - 1))


def minimax_layers(N):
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


def bridge(w, n):
    """Steps: rank r -> +1 if East (bit 0), -1 if West (bit 1). Returns X[0..2n], steps."""
    X = [0]
    st = []
    for r in range(2 * n):
        s = -1 if w >> r & 1 else 1
        st.append(s)
        X.append(X[-1] + s)
    return X, st


def profile(X, st, n):
    """D[c] = # down steps ending at level c; T(k) = 2 N_k - n + k."""
    D = {}
    for r, s in enumerate(st):
        if s < 0:
            D[X[r + 1]] = D.get(X[r + 1], 0) + 1
    m, M = min(X), max(X)
    N = {}
    acc = 0
    for k in range(M + 1, m - 2, -1):
        acc += D.get(k, 0)
        N[k] = acc
    T = {k: 2 * N[k] - n + k for k in range(m, M + 1)}
    return D, T, m, M


def Hbold(T, m, M):
    return max(k for k in range(m, M + 1) if T[k] >= 0)


def wastlund_lo_and_flags(w, n):
    W, E = hands(w, n)
    if W[0] > E[-1]:
        return n, n, "extW", None
    if E[0] > W[-1]:
        return -n, -n, "extE", None
    A = lambda i, j: 1 if W[i - 1] > E[j - 1] else -1
    Tw = {k: sum(A(i, i + k) for i in range(max(1, 1 - k), min(n, n - k) + 1)) for k in range(-n + 1, n)}
    zero = [k for k in Tw if Tw[k] == 0]
    H = compute_H(W, E)
    if zero:
        return zero[0], H, "zero", Tw
    lo = next(k for k in range(-n + 1, n - 1) if Tw[k] > 0 and Tw[k + 1] < 0)
    eastace = E[-1] > W[-1]
    exc = (H == lo + 1) if eastace else (H == lo)
    return lo, H, ("exc" if exc else "gen"), Tw


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    for n, V in minimax_layers(N):
        full = (1 << (2 * n)) - 1
        tot = comb(2 * n, n)
        sumS = 0
        cost = 0
        bad = 0
        nz = exc = 0
        excbad = 0
        # decomposition pieces (exact integer counts)
        gen_cost = 0
        z_west = 0
        exc_gc = exc_gn = 0
        # rotation-side sums (times 2n)
        rot_gen = Fraction(0)
        rot_zw = Fraction(0)
        for w in V:
            X, st = bridge(w, n)
            D, T, m, M = profile(X, st, n)
            Hb = Hbold(T, m, M)
            lo, H, kind, Tw = wastlund_lo_and_flags(w, n)
            odd = (n + H) & 1
            # 1. minimax both leads
            if V[w] != H - odd or V[full ^ w] != -H - odd:
                bad += 1
            sumS += V[w]
            cost += odd
            # 3. bridge encoding
            if Tw is not None:
                for k in range(-n + 1, n):
                    tk = 2 * sum(1 for i, x in enumerate(X[1:]) if st[i] < 0 and x >= k) - n + k
                    assert tk == Tw[k], (n, w, k)
            assert Hb == lo, (n, w, Hb, lo, kind)
            # 4. exceptions near zero
            a = 1 if st[-1] < 0 else 0  # West holds the ace (top rank)
            if kind == "exc":
                exc += 1
                if a == 0 and T[lo + 1] not in (-1, -2):
                    excbad += 1
                if a == 1 and T[lo] not in (1, 2):
                    excbad += 1
            gc = (n + Hb + a) & 1
            gen_cost += gc
            if kind in ("zero", "extW", "extE"):
                nz += 1
                z_west += a
                assert not (a == 1 and gc == 0) and not (a == 0 and gc == 1)
            if kind == "exc":
                if gc:
                    exc_gc += 1
                else:
                    exc_gn += 1
            # 5. rotation-side: (1/2n) sum_c (-1)^{V(c)} (D_{c-1} - D_c) and (1/2n) sum_{V(c)=0} D_c
            for c in range(m, M + 1):
                G = max(j for j in range(m, M + 1) if T[j] >= c)
                Vc = T[G] - c
                sgn = -1 if Vc & 1 else 1
                rot_gen += Fraction(sgn * (D.get(c - 1, 0) - D.get(c, 0)), 2 * n)
                if Vc == 0:
                    rot_zw += Fraction(D.get(c, 0), 2 * n)
        P = Fraction(cost, tot)
        Sbar = Fraction(sumS, tot)
        # direct E(-1)^{n+Hb+a} = 1 - 2 P(gen cost); rotation formula gives sum_X (1/2n) sum_c ...
        direct_gen = Fraction(tot - 2 * gen_cost, tot)
        assert direct_gen == rot_gen / tot, (n, direct_gen, rot_gen / tot)
        assert Fraction(z_west, tot) == rot_zw / tot, (n, z_west, rot_zw)
        decomp = direct_gen / 2 + Fraction(z_west + exc_gc - exc_gn, tot)
        assert Fraction(1, 2) - P == decomp
        print(f"n={n}: minimax mismatches={bad}  Sbar={Sbar}  -P_n={-P}  equal={Sbar == -P}  "
              f"zero={nz} exc={exc} exc_not_near_zero={excbad}  "
              f"[1/2-P = {float(direct_gen/2):+.4f} (generic) + {z_west/tot:.4f} (Z,West ace) "
              f"+ {(exc_gc-exc_gn)/tot:+.4f} (exc net)]", flush=True)


if __name__ == "__main__":
    main()
