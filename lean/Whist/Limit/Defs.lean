import Whist.W91.Main
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Order.Chebyshev

/-!
# The limit `S̄ₙ → −1/2`: definitions (`proof/limit.md` §3–§8, `proof/L6.md`)

Conventions as in `Whist/Bridge.lean`: a deal `d : List Bool` has `d[i] = true` iff West holds
card `i + 1`, which is a down-step (`stepOf true = −1`); `bridge d = [X_0, …, X_{2n}]`.

* `lev d r = X_r`; `rot r d = d.rotate r = (ξ_{r+1}, …, ξ_{2n}, ξ_1, …, ξ_r)`.
* `vis d c = Σ_{r : X_r = c} ξ_r = U_c − D_c` (steps `r = 1..2n`), `L d c = #{r : X_r = c}`.
* `visAbs n d = Σ_{c=−n}^{n} |U_c − D_c|`, `Q n = Σ_deals visAbs` (`= 2n · δ_n · C(2n,n)`).
* `G n d c = max {j ∈ [m, M] : T_j ≥ c}`, so `median n d = G n d 0`.
* `nearZero` (**NZ**): `|T_k| ≤ 2` for some `k ∈ [m, M]`; `hstar d = max(M, −m)`.
* `good k y`: the partial sums of `y` stay `> −k` before the end and equal `−k` at the end;
  `goodNum k j` counts the good `y` with `j` up-steps (`= Cat_k(j)`, the number of `k`-tuples of
  Dyck paths of total semilength `j`).
-/

namespace Whist.Limit
open Whist

/-- `X_r`, the level after `r` steps. -/
def lev (d : List Bool) (r : Nat) : Int := (bridge d).getD r 0

/-- The rotation `ρ_r`: start the deal at card `r + 1`. -/
def rot (r : Nat) (d : List Bool) : List Bool := d.rotate r

/-- `U_c − D_c = Σ_{1 ≤ r ≤ 2n, X_r = c} ξ_r`. -/
def vis (d : List Bool) (c : Int) : Int :=
  ((List.range d.length).map fun r => if lev d (r + 1) = c then stepOf (d.getD r false) else 0).sum

/-- `L_c = #{1 ≤ r ≤ 2n : X_r = c}`, the local time at level `c`. -/
def L (d : List Bool) (c : Int) : Nat :=
  ((List.range d.length).filter fun r => decide (lev d (r + 1) = c)).length

/-- `Σ_{c=−n}^{n} |U_c − D_c|`. -/
def visAbs (n : Nat) (d : List Bool) : Nat := ((intRange (-n) n).map fun c => (vis d c).natAbs).sum

/-- `Q n = Σ_deals Σ_c |U_c − D_c|`. -/
def Q (n : Nat) : Nat := ((deals n).map (visAbs n)).sum

/-- `G(c) = max {j ∈ [m, M] : T_j ≥ c}` (`m` if the set is empty). -/
def G (n : Nat) (d : List Bool) (c : Int) : Int :=
  ((intRange (pathMin d) (pathMax d)).filter fun j => decide (c ≤ Tp n d j)).foldr max (pathMin d)

/-- **NZ**: `|T_k| ≤ 2` for some `k ∈ [m, M]`. -/
def nearZero (n : Nat) (d : List Bool) : Bool :=
  (intRange (pathMin d) (pathMax d)).any fun k => decide (-2 ≤ Tp n d k ∧ Tp n d k ≤ 2)

/-- `max(M, −m)`. -/
def hstar (d : List Bool) : Int := max (pathMax d) (-pathMin d)

/-- Sum of the steps of `y`. -/
def psum (y : List Bool) : Int := (y.map stepOf).sum

/-- `y` is `k`-good: total `−k`, every proper prefix `> −k`. -/
def good (k : Nat) (y : List Bool) : Bool :=
  decide (psum y = -(k : Int)) && (List.range y.length).all fun t => decide (-(k : Int) < psum (y.take t))

/-- `Cat_k(j)`: the `k`-good sequences with `j` up-steps (length `2j + k`). -/
def goodNum (k j : Nat) : Nat :=
  ((boolLists (2 * j + k)).filter fun y => good k y && y.count false == j).length

theorem median_eq_G (n : Nat) (d : List Bool) : median n d = G n d 0 := rfl

end Whist.Limit
