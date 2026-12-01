"""Wästlund (2005), Theorems 8.1 and 9.1: value of single-suit whist from the matrix A.

West = player on lead in our convention (L). Cards are ranks 0..2n-1.
A[i][j] = +1 if W_i > E_j else -1 (both hands sorted ascending, 1-indexed in the paper).
T_k = sum of A over the diagonal j - i = k.
West takes (n + H)/2 tricks, rounded down if West leads and up if East leads (Thm 8.1),
with H in {H_lo, H_hi} chosen by Thm 9.1.
"""


def hands(w, n):
    W = [p for p in range(2 * n) if w >> p & 1]
    E = [p for p in range(2 * n) if not w >> p & 1]
    return W, E


def compute_H(W, E):
    n = len(W)
    # A as a function with paper's 1-based indices
    def A(i, j):
        return 1 if W[i - 1] > E[j - 1] else -1

    if W[0] > E[-1]:
        return n
    if E[0] > W[-1]:
        return -n
    T = {k: sum(A(i, i + k) for i in range(max(1, 1 - k), min(n, n - k) + 1)) for k in range(-n + 1, n)}
    zero = [k for k in T if T[k] == 0]
    if zero:
        return zero[0]
    lo = next(k for k in range(-n + 1, n - 1) if T[k] > 0 and T[k + 1] < 0)
    hi = lo + 1

    def S(rng, f):
        return sum(f(i) for i in rng)

    if E[-1] > W[-1]:  # East has the ace: H = hi iff conditions 1-3 hold
        c1 = hi >= 0
        c2 = c1 and S(range(2, n - hi), lambda i: A(i, i + hi)) >= 0
        c3 = c2 and any(
            S(range(2, 2 * k + 1), lambda i: A(i, i + lo)) > 0
            and S(range(2 * k + 1, n - hi), lambda i: A(i, i + hi)) > 0
            for k in range(1, n) if 2 * k + 1 <= n - hi - 1
        )
        return hi if c3 else lo
    else:  # West has the ace: H = hi unless conditions 1-3 hold
        c1 = lo <= 0
        c2 = c1 and S(range(2, n + lo), lambda i: A(i - lo, i)) <= 0
        c3 = c2 and any(
            S(range(2, 2 * k + 1), lambda i: A(i - hi, i)) < 0
            and S(range(2 * k + 1, n + lo), lambda i: A(i - lo, i)) < 0
            for k in range(1, n) if 2 * k + 1 <= n + lo - 1
        )
        return lo if c3 else hi


def score_on_lead(w, n):
    """Optimal score (leader tricks - follower tricks) with West (bits=1) on lead."""
    H = compute_H(*hands(w, n))
    tricks = (n + H) // 2  # rounded down: West leads
    return 2 * tricks - n
