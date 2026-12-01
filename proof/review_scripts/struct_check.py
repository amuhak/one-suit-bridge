"""Independent exact checks of L1-L5 of limit.md for all deals, n <= N (own code, not the authors')."""
import sys
from fractions import Fraction
from itertools import combinations
from math import comb, sqrt, pi
from multiprocessing import Pool
from minimax_check_lib import wastlund_H


def analyse(n, Wt):
    Ws = set(Wt)
    W = list(Wt); E = [r for r in range(2 * n) if r not in Ws]
    xi = [-1 if r in Ws else 1 for r in range(2 * n)]          # xi_{r+1}
    X = [0]
    for s in xi:
        X.append(X[-1] + s)
    m, M = min(X), max(X)
    D = {}; L = {}
    for r in range(1, 2 * n + 1):
        L[X[r]] = L.get(X[r], 0) + 1
        if xi[r - 1] < 0:
            D[X[r]] = D.get(X[r], 0) + 1
    d = lambda c: D.get(c, 0)
    l = lambda c: L.get(c, 0)
    Nk = lambda k: sum(v for c, v in D.items() if c >= k)
    T = lambda k: 2 * Nk(k) - n + k
    # L1: paper T_k vs bridge formula
    A = lambda i, j: 1 if W[i - 1] > E[j - 1] else -1
    for k in range(-(n - 1), n):
        Tp = sum(A(i, i + k) for i in range(1, n + 1) if 1 <= i + k <= n)
        assert Tp == T(k), ('L1', n, Wt, k)
    for k in range(m - 3, M + 4):
        if k <= m: assert T(k) == n + k
        if k >= M: assert T(k) == k - n
    for k in range(m, M):
        assert T(k + 1) - T(k) == 1 - 2 * d(k) and d(k) >= 1
    for c in range(m - 1, M + 2):
        assert l(c) == d(c) + d(c - 1)      # U_c = D_{c-1}
    Hb = max(k for k in range(m, M + 1) if T(k) >= 0)
    H, kind = wastlund_H(W, E)
    lo = H if kind in ('zero', 'extW', 'extE') else (H - 1 if (kind == 'gen') == (W[-1] > E[-1]) else H)
    # careful: for gen/exc compute lo directly
    if kind in ('gen', 'exc'):
        Tw = {k: T(k) for k in range(-(n - 1), n)}
        lo = [k for k in range(-(n - 1), n - 1) if Tw[k] > 0 and Tw[k + 1] < 0][0]
    assert Hb == lo, ('Hb', n, Wt)
    a = 1 if xi[-1] < 0 else 0
    Z = any(T(k) == 0 for k in range(m, M + 1))
    assert Z == (kind in ('zero', 'extW', 'extE'))
    exc = kind == 'exc'
    gc = (n + Hb + a) & 1
    # Lemma 2
    if kind == 'gen':
        assert H == Hb + a
    if Z:
        assert H == Hb and (n + H) % 2 == 0
    if exc:
        if a == 0: assert T(Hb + 1) in (-1, -2), ('L2', Wt)
        else: assert T(Hb) in (1, 2), ('L2', Wt)
    NZ = any(abs(T(k)) <= 2 for k in range(m, M + 1))
    assert not (Z or exc) or NZ
    odd = (n + H) & 1
    assert odd == gc - (1 if (Z and a) else 0) - (1 if (exc and gc) else 0) + (1 if (exc and not gc) else 0)
    # rotations
    Tv = {k: T(k) for k in range(m, M + 1)}
    G = lambda c: max(j for j in range(m, M + 1) if Tv[j] >= c)
    rot_g = 0; rot_zw = 0; rot_zf = 0; rot_inv = Fraction(0); rot_nz = 0; rot_top = 0
    for c in range(m, M + 1):
        j = G(c); V = Tv[j] - c
        rot_g += (-1) ** (V & 1) * (d(c - 1) - d(c))
        if V == 0:
            rot_zw += d(c); rot_zf += l(c)
        if j < M:
            rot_inv += Fraction(l(c), 2 * d(j) - 1)
            nzc = V <= 2 or V >= 2 * d(j) - 3
        else:
            rot_top += l(c)
            nzc = True
        if nzc:
            rot_nz += l(c)
    tvL = sum(abs(l(c) - l(c - 1)) for c in range(m - 1, M + 3))
    tvD = sum(abs(d(c - 1) - d(c)) for c in range(m - 1, M + 3))
    # per-deal L5 inequality (rotation-sum form)
    assert rot_nz <= 5 * rot_inv + 5 * tvL + rot_top, ('L5 per deal', Wt)
    assert tvL <= 2 * tvD
    # Lemma 4 sharp form: E|D_{c-1}-D_c| = E f(L_c)
    lem4 = {c: (abs(d(c - 1) - d(c)), l(c)) for c in range(-n - 1, n + 2)}
    return dict(sgn=(-1) ** ((n + Hb + a) & 1), odd=odd, Za=int(Z and a), Z=int(Z), exc=int(exc),
                excgc=int(exc and gc), excgn=int(exc and not gc), NZ=int(NZ),
                inv=Fraction(1, 2 * d(Hb) - 1) if Hb < M else Fraction(0), top=int(Hb == M),
                rot_g=rot_g, rot_zw=rot_zw, rot_zf=rot_zf, rot_inv=rot_inv, rot_nz=rot_nz, rot_top=rot_top,
                tvL=tvL, tvD=tvD, R=M - m, lem4=lem4, DH=d(Hb), xi=xi, Hb=Hb, m=m, M=M)


def rotation_direct(n, xi, Tfun_cache=None):
    """Direct check that NZ(rho_r xi) matches the formula, and H(Y)=G(c)-c etc. Returns count."""
    pass


def f_iid(Lc):
    """E|1 + S_{L-1}|, S = sum of L-1 fair signs."""
    if Lc == 0:
        return Fraction(0)
    k = Lc - 1
    return sum(Fraction(comb(k, j), 2 ** k) * abs(1 + 2 * j - k) for j in range(k + 1))


def run_part(args):
    n, part, P = args
    acc = dict(sgn=0, odd=0, Za=0, Z=0, exc=0, excgc=0, excgn=0, NZ=0, inv=Fraction(0), top=0, rot_g=0, rot_zw=0,
               rot_zf=0, rot_inv=Fraction(0), rot_nz=0, rot_top=0, tvL=0, tvD=0, R=0)
    lhs4 = {}; rhs4 = {}; sharp4 = {}
    for idx, Wt in enumerate(combinations(range(2 * n), n)):
        if idx % P != part:
            continue
        res = analyse(n, Wt)
        for k in acc:
            acc[k] += res[k]
        for c, (dd, Lc) in res['lem4'].items():
            lhs4[c] = lhs4.get(c, 0) + dd
            rhs4[c] = rhs4.get(c, 0) + ((1 + sqrt(Lc)) if Lc >= 1 else 0)
            sharp4[c] = sharp4.get(c, Fraction(0)) + f_iid(Lc)
    return acc, lhs4, rhs4, sharp4


POOL = None


def run_n(n):
    tot = comb(2 * n, n)
    P = 8
    parts = POOL.map(run_part, [(n, i, P) for i in range(P)])
    acc, lhs4, rhs4, sharp4 = parts[0]
    for a2, l2, r2, s2 in parts[1:]:
        for k in acc: acc[k] += a2[k]
        for c in l2:
            lhs4[c] = lhs4.get(c, 0) + l2[c]; rhs4[c] = rhs4.get(c, 0) + r2[c]; sharp4[c] = sharp4.get(c, 0) + s2[c]
    return finish(n, tot, acc, lhs4, rhs4, sharp4)


def run_n_old(n):
    tot = comb(2 * n, n)
    acc = dict(sgn=0, odd=0, Za=0, Z=0, exc=0, excgc=0, excgn=0, NZ=0, inv=Fraction(0), top=0, rot_g=0, rot_zw=0,
               rot_zf=0, rot_inv=Fraction(0), rot_nz=0, rot_top=0, tvL=0, tvD=0, R=0)
    lhs4 = {}; rhs4 = {}; sharp4 = {}
    for Wt in combinations(range(2 * n), n):
        res = analyse(n, Wt)
        for k in acc:
            acc[k] += res[k]
        for c, (dd, Lc) in res['lem4'].items():
            lhs4[c] = lhs4.get(c, 0) + dd
            rhs4[c] = rhs4.get(c, 0) + ((1 + sqrt(Lc)) if Lc >= 1 else 0)
            sharp4[c] = sharp4.get(c, Fraction(0)) + f_iid(Lc)
    return finish(n, tot, acc, lhs4, rhs4, sharp4)


def finish(n, tot, acc, lhs4, rhs4, sharp4):
    F = lambda x: Fraction(x, tot) if not isinstance(x, Fraction) else x / tot
    P = F(acc['odd'])
    gen = F(acc['sgn']) / 2
    star = gen + F(acc['Za']) + F(acc['excgc'] - acc['excgn'])
    out = []
    out.append(f"n={n}: 1/2-P={float(Fraction(1, 2) - P):.6f}  (star) exact: {Fraction(1, 2) - P == star}  "
               f"P(Z,a=1)=P(Z)/2: {2 * acc['Za'] == acc['Z']}")
    # rotation identities
    ok3 = (Fraction(acc['rot_g'], 2 * n) == acc['sgn'] and Fraction(acc['rot_zw'], 2 * n) == acc['Za']
           and Fraction(acc['rot_zf'], 2 * n) == acc['Z'] and acc['rot_inv'] / (2 * n) == acc['inv']
           and Fraction(acc['rot_nz'], 2 * n) == acc['NZ'] and Fraction(acc['rot_top'], 2 * n) == acc['top'])
    out.append(f"   rotation identities (3a,3b,3c, NZ, top) exact: {ok3}   P(H=M)*C={acc['top']}")
    delta = acc['tvD'] / (2 * n * tot)
    ER = acc['R'] / tot
    dbound = (ER + 2 + sqrt(2 * n * (ER + 2))) / (2 * n)
    lem4ok = all(lhs4[c] <= rhs4[c] + 1e-9 for c in lhs4)
    sharpok = all(Fraction(lhs4[c]) == sharp4[c] for c in lhs4)
    out.append(f"   delta_n={delta:.5f} n^1/4 delta={delta * n ** .25:.4f}  bound={dbound:.4f}  ER={ER:.4f} <= sqrt(2 pi n)={sqrt(2 * pi * n):.4f}"
               f"  Lemma4 per level ok={lem4ok}  E|D_(c-1)-D_c| = E f_iid(L_c) exactly: {sharpok}")
    pnz = acc['NZ'] / tot
    einv = float(acc['inv'] / tot)
    tvl = acc['tvL'] / (2 * n * tot)
    b5 = 5 * einv + 5 * tvl + 1 / tot
    out.append(f"   P(Z)={acc['Z'] / tot:.4f} P(Exc)={acc['exc'] / tot:.4f} P(NZ)={pnz:.4f}  L5 bound={b5:.4f} "
               f"(5E[1/(2D-1)]={5 * einv:.4f}, 5/2n E TV_L={5 * tvl:.4f} <= 10 delta={10 * delta:.4f})"
               f"  final |1/2-P|={float(Fraction(1, 2) - P):.4f} <= {delta / 2 + b5:.4f}")
    out.append(f"   generic={float(gen):+.6f} n*gen*(-1)^(n+1)={float(gen) * n * (-1) ** (n + 1):.4f} "
               f"zero={float(F(acc['Za'])):.6f} excnet={float(F(acc['excgc'] - acc['excgn'])):+.6f}")
    return "\n".join(out)


if __name__ == '__main__':
    N = int(sys.argv[1]); N0 = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    with Pool(8) as p:
        POOL = p
        for n in range(N0, N + 1):
            print(run_n(n), flush=True)
