"""Fit (1/2 - P_n) sqrt(n) = c + (alpha + (-1)^(n+1) beta)/sqrt(n) [+ gamma/n] from data/*.txt (weighted LS)."""
import re, sys, math
from pathlib import Path
import numpy as np

d = Path(__file__).resolve().parent / "data"
rows = []
for f in ("exact.txt", "sample.txt"):
    if not (d / f).exists():
        continue
    txt = (d / f).read_text()
    for blk in re.split(r"(?=^n=)", txt, flags=re.M):
        m = re.match(r"n=(\d+)", blk)
        if not m:
            continue
        n = int(m.group(1))
        r = re.search(r"reduced estimator: \(1/2-P\)\*sqrt\(n\)=([-\d.]+) \+- ([\d.]+)", blk)
        g = re.search(r"E g/2=([-\d.]+).*P\(Z,W\)=([-\d.]+)\(rot ([-\d.]+)\)\s+excnet=([-\d.]+)", blk)
        rows.append((n, float(r.group(1)), max(float(r.group(2)), 1e-4), f, *map(float, g.groups())))
nmin = int(sys.argv[1]) if len(sys.argv) > 1 else 10
print(" n      (1/2-P)sqrt(n)    generic   zero(rot)  excnet   [all x sqrt(n)]")
for n, y, s, f, gg, zw, zwr, ex in sorted(rows):
    print(f"{n:6d}  {y:.4f} +- {s:.4f}  {gg:+.4f}   {zwr:.4f}   {ex:+.4f}  {f}")
R = [r for r in rows if r[0] >= nmin]
for withg in (False, True):
    X = []; Y = []; W = []
    for n, y, s, *_ in R:
        row = [1, 1 / math.sqrt(n), (-1) ** (n + 1) / math.sqrt(n)]
        if withg:
            row.append(1 / n)
        X.append(row); Y.append(y); W.append(1 / s)
    X = np.array(X) * np.array(W)[:, None]; Y = np.array(Y) * np.array(W)
    coef, res, *_ = np.linalg.lstsq(X, Y, rcond=None)
    cov = np.linalg.inv(X.T @ X)
    dof = len(Y) - len(coef)
    chi2 = float(((X @ coef - Y) ** 2).sum())
    names = ["c", "alpha", "beta", "gamma"]
    print(f"n>={nmin} fit{' +gamma/n' if withg else ''}: " + "  ".join(
        f"{nm}={v:.4f}+-{math.sqrt(cov[i, i]):.4f}" for i, (nm, v) in enumerate(zip(names, coef))),
        f" chi2/dof={chi2:.1f}/{dof}")
print(f"1/(2 sqrt(pi)) = {1 / (2 * math.sqrt(math.pi)):.5f}")
