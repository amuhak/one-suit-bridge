import Whist.Basic

namespace Whist

/-- All `2^k` boolean lists of length `k`. -/
def boolLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (boolLists k).map (true :: ·) ++ (boolLists k).map (false :: ·)

/-- Positions (numbered from `s`) whose entry equals `p`. -/
def cardsOf (p : Bool) : Nat → List Bool → List Nat
  | _, [] => []
  | s, x :: xs => if x = p then s :: cardsOf p (s + 1) xs else cardsOf p (s + 1) xs

/-- A deal of the cards `1..2n` is a boolean list of length `2n` with `n` entries `true`;
the leader holds the cards marked `true`, the follower the cards marked `false`. -/
def leaderHand (d : List Bool) : List Nat := cardsOf true 1 d
def followerHand (d : List Bool) : List Nat := cardsOf false 1 d

/-- All deals of `1..2n`: one per `n`-subset `L` of `{1..2n}`, with `R` its complement. -/
def deals (n : Nat) : List (List Bool) :=
  (boolLists (2 * n)).filter (fun d => d.count true == n)

/-- `Σ_{L ⊆ {1..2n}, |L| = n} V(L, {1..2n} \ L)`. -/
def dealSum (n : Nat) : Int :=
  ((deals n).map fun d => V n (leaderHand d) (followerHand d)).sum

end Whist
