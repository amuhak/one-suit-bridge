import Whist.Deals

/-!
# Wästlund's quantities for a deal, and the hypothesis `WastlundHyp`

Reference: J. Wästlund, *A solution of two-person single-suit whist*, Electron. J. Combin. 12
(2005), #R43. West is the player on lead in `V` (the leader, `leaderHand d`); East is the
follower. Both hands are listed in increasing order (`cardsOf` scans the cards upward), so
`W i` and `E j` below are the paper's `W_i`, `E_j` (1-indexed).

* `A n d i j` — the paper's matrix: `+1` if `W_i > E_j`, `−1` otherwise, for `1 ≤ i, j ≤ n`.
  Indices outside `1..n` give `0`; with that convention every diagonal sum may be written
  over `i = 1..n`.
* `T n d k = Σ_{i=1}^n A(i, i+k)`, the diagonal sum `T_k` (p. 6).
* `Hbars n d = (H̲, H̄)` (p. 8).
* `H n d`, the `H` of Theorem 9.1 (pp. 16–17): when `H̲ ≠ H̄`, the ace rule plus the three
  conditions decide between them.

Everything here is computable and kernel-reducible, so it can be checked by `decide +kernel`.
-/

namespace Whist

/-- `Σ_{i = lo}^{lo + c - 1} f i`. -/
def sumFrom (f : Int → Int) : Int → Nat → Int
  | _, 0 => 0
  | lo, c + 1 => f lo + sumFrom f (lo + 1) c

/-- `Σ_{i = lo}^{hi} f i`; an empty range (`hi < lo`) gives `0`. -/
def isum (lo hi : Int) (f : Int → Int) : Int := sumFrom f lo (hi + 1 - lo).toNat

/-- The integers `lo, lo + 1, …, hi` (empty if `hi < lo`). -/
def intRange (lo hi : Int) : List Int :=
  (List.range (hi + 1 - lo).toNat).map fun (t : Nat) => lo + (t : Int)

/-- West's `i`-th lowest card `W_i` (1-indexed). -/
def wCard (d : List Bool) (i : Int) : Nat := (leaderHand d).getD (i - 1).toNat 0

/-- East's `j`-th lowest card `E_j` (1-indexed). -/
def eCard (d : List Bool) (j : Int) : Nat := (followerHand d).getD (j - 1).toNat 0

/-- Wästlund's matrix `A_{i,j}`: `+1` if `W_i > E_j`, else `−1`, for `1 ≤ i, j ≤ n`;
`0` outside that range. -/
def A (n : Nat) (d : List Bool) (i j : Int) : Int :=
  if 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n then (if eCard d j < wCard d i then 1 else -1) else 0

/-- The diagonal sum `T_k = Σ_{j - i = k} A_{i,j}`. -/
def T (n : Nat) (d : List Bool) (k : Int) : Int := isum 1 n fun i => A n d i (i + k)

/-- All of West's cards are higher than all of East's. -/
def allWestHigh (d : List Bool) : Bool :=
  (leaderHand d).all fun w => (followerHand d).all fun e => decide (e < w)

/-- All of East's cards are higher than all of West's. -/
def allEastHigh (d : List Bool) : Bool :=
  (followerHand d).all fun e => (leaderHand d).all fun w => decide (w < e)

/-- `(H̲, H̄)`, p. 8:
* `H̲ = H̄ = n` if all West's cards are high;
* `H̲ = H̄ = −n` if all East's cards are high;
* `H̲ = H̄ = k` if `T_k = 0`;
* `H̲ = k`, `H̄ = k + 1` if `T_k > 0` and `T_{k+1} < 0`,
where `k` ranges over `−n < k < n` (the diagonals of `A`). By Lemma 5.2 exactly one case
applies; the final `(0, 0)` is unreachable on deals with `n ≥ 1` (`Hbars_cases` in
`Whist/Median.lean`). -/
def Hbars (n : Nat) (d : List Bool) : Int × Int :=
  if allWestHigh d then (n, n)
  else if allEastHigh d then (-n, -n)
  else
    match (intRange (-n + 1) (n - 1)).find? (fun k => T n d k == 0) with
    | some k => (k, k)
    | none =>
      match (intRange (-n + 1) (n - 2)).find? (fun k => 0 < T n d k && T n d (k + 1) < 0) with
      | some k => (k, k + 1)
      | none => (0, 0)

/-- `H̲`. -/
def Hlo (n : Nat) (d : List Bool) : Int := (Hbars n d).1
/-- `H̄`. -/
def Hhi (n : Nat) (d : List Bool) : Int := (Hbars n d).2

/-- East holds the ace (the top card): `E_n > W_n`. -/
def eastAce (n : Nat) (d : List Bool) : Bool := decide (wCard d n < eCard d n)

/-! Theorem 9.1, East holds the ace: `H = H̄` iff conditions 1–3 hold. -/

/-- Condition 1: `H̄ ≥ 0`. -/
def condE1 (n : Nat) (d : List Bool) : Bool := decide (0 ≤ Hhi n d)

/-- Condition 2: `A_{2,2+H̄} + A_{3,3+H̄} + ⋯ + A_{n−1−H̄,n−1} ≥ 0`. -/
def condE2 (n : Nat) (d : List Bool) : Bool :=
  decide (0 ≤ isum 2 (n - 1 - Hhi n d) fun i => A n d i (i + Hhi n d))

/-- Condition 3: some `k` has `Σ_{i=2}^{2k} A_{i,i+H̲} > 0` and
`Σ_{i=2k+1}^{n−H̄−1} A_{i,i+H̄} > 0`. Only `1 ≤ k ≤ n` is searched: for `k ≤ 0` the first sum
is empty, and for `k > n` (given condition 1) the second is (`condE3_iff`). -/
def condE3 (n : Nat) (d : List Bool) : Bool :=
  (intRange 1 n).any fun k =>
    decide (0 < isum 2 (2 * k) fun i => A n d i (i + Hlo n d)) &&
    decide (0 < isum (2 * k + 1) (n - Hhi n d - 1) fun i => A n d i (i + Hhi n d))

/-! Theorem 9.1, West holds the ace: `H = H̄` unless conditions 1–3 hold. -/

/-- Condition 1: `H̲ ≤ 0`. -/
def condW1 (n : Nat) (d : List Bool) : Bool := decide (Hlo n d ≤ 0)

/-- Condition 2: `A_{2−H̲,2} + A_{3−H̲,3} + ⋯ + A_{n−1,n−1+H̲} ≤ 0`. -/
def condW2 (n : Nat) (d : List Bool) : Bool :=
  decide ((isum 2 (n - 1 + Hlo n d) fun i => A n d (i - Hlo n d) i) ≤ 0)

/-- Condition 3: some `k` has `Σ_{i=2}^{2k} A_{i−H̄,i} < 0` and
`Σ_{i=2k+1}^{n+H̲−1} A_{i−H̲,i} < 0`. Only `1 ≤ k ≤ n` is searched (as for `condE3`; `condW3_iff`). -/
def condW3 (n : Nat) (d : List Bool) : Bool :=
  (intRange 1 n).any fun k =>
    decide ((isum 2 (2 * k) fun i => A n d (i - Hhi n d) i) < 0) &&
    decide ((isum (2 * k + 1) (n + Hlo n d - 1) fun i => A n d (i - Hlo n d) i) < 0)

/-- Wästlund's `H` (Theorem 9.1). If `H̲ = H̄` it is their common value. Otherwise, if East
holds the ace, `H = H̄` exactly when conditions E1–E3 hold; if West holds the ace, `H = H̲`
exactly when conditions W1–W3 hold. -/
def H (n : Nat) (d : List Bool) : Int :=
  if Hlo n d = Hhi n d then Hlo n d
  else if eastAce n d then
    (if condE1 n d && condE2 n d && condE3 n d then Hhi n d else Hlo n d)
  else
    (if condW1 n d && condW2 n d && condW3 n d then Hlo n d else Hhi n d)

/-- Theorem 8.1 at one deal, with West (the leader) as Wästlund's West. West takes
`(n + H)/2` tricks, rounded down when West leads and up when East leads; the scores are
`tricks − (n − tricks)`. (`Int` division by `2` rounds toward `−∞`, so `x / 2 = ⌊x/2⌋` and
`(x + 1) / 2 = ⌈x/2⌉`.) -/
def HypAt (n : Nat) (d : List Bool) : Prop :=
  V n (leaderHand d) (followerHand d) = 2 * ((n + H n d) / 2) - n ∧
  V n (followerHand d) (leaderHand d) = -(2 * ((n + H n d + 1) / 2) - n)

/-- **Wästlund's Theorems 8.1 + 9.1**, for every deal of every size. This is a hypothesis:
theorems that rely on it take `(h : WastlundHyp)` as an argument. -/
def WastlundHyp : Prop := ∀ n, ∀ d ∈ deals n, HypAt n d

end Whist
