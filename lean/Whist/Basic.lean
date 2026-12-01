/-!
# Two-person single-suit whist: the definition

Hands are lists of distinct naturals (cards). The leader holds `L`, the follower `R`.
The leader plays `a ∈ L`, the follower replies `b ∈ R`; if `a > b` the leader scores and
leads again, otherwise the follower scores and leads.

`V n L R` is the full minimax value (leader tricks − follower tricks) when each hand has
`n` cards:

  V(∅,∅) = 0,
  V(L,R) = max_{a∈L} min_{b∈R} (a > b ? 1 + V(L−a, R−b) : −1 − V(R−b, L−a)).

No pruning: every lead and every reply is examined.
-/

namespace Whist

/-- `max_{a ∈ l} f a` (the empty list gives `0`; `V` never uses that case). -/
def maxOver (f : Nat → Int) : List Nat → Int
  | [] => 0
  | [a] => f a
  | a :: b :: l => max (f a) (maxOver f (b :: l))

/-- `min_{b ∈ l} f b` (the empty list gives `0`; `V` never uses that case). -/
def minOver (f : Nat → Int) : List Nat → Int
  | [] => 0
  | [a] => f a
  | a :: b :: l => min (f a) (minOver f (b :: l))

/-- Minimax value with `n` cards in each hand; leader holds `L`, follower holds `R`. -/
def V : Nat → List Nat → List Nat → Int
  | 0, _, _ => 0
  | n + 1, L, R =>
    maxOver (fun a => minOver (fun b =>
      if a > b then 1 + V n (L.erase a) (R.erase b)
      else -1 - V n (R.erase b) (L.erase a)) R) L

/-- The value of a deal: `V` at the common hand size. -/
def value (L R : List Nat) : Int := V L.length L R

end Whist
