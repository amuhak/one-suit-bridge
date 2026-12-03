import Whist.Decomposition
import Whist.Fast

/-!
# Proof of Wästlund's Theorems 8.1 + 9.1: shared definitions

Plan. `Value n` says every deal of size `n` has `V = F n H`. Induction on `n`: the value of a
deal of size `n + 1` is `max_i min_j` of the first-trick payoffs, and by induction each payoff
is `payD`, a function of `H` of the remaining deal. So the inductive step reduces to two pure
statements about `H` (`LeadGe`, `SecondGe`), proved by Wästlund's case analysis
(Theorem 8.2 for `H̲`; cases I–IV of Theorem 9.1 for `H̄`).

The remaining deal is described only through the matrix `A` (`IsDel`), so the case analysis
never touches card lists.
-/

namespace Whist
namespace W91

/-- Theorem 8.1's score for the player on lead: `2⌊(n+h)/2⌋ − n`. -/
def F (n : Nat) (h : Int) : Int := 2 * ((n + h) / 2) - n

/-- Theorem 8.1's score for West when East is on lead: `2⌈(n+h)/2⌉ − n = −F n (−h)`. -/
def G (n : Nat) (h : Int) : Int := -F n (-h)

/-- `d'` (size `n`) is the deal `d` (size `n + 1`) after West's `i`-th lowest and East's
`j`-th lowest cards are played, seen through the matrix `A`: row `i` and column `j` deleted. -/
structure IsDel (n : Nat) (d d' : List Bool) (i j : Int) : Prop where
  mem : d ∈ deals (n + 1)
  mem' : d' ∈ deals n
  i1 : 1 ≤ i
  i2 : i ≤ n + 1
  j1 : 1 ≤ j
  j2 : j ≤ n + 1
  entry : ∀ p q : Int, 1 ≤ p → p ≤ n → 1 ≤ q → q ≤ n →
    A n d' p q = A (n + 1) d (if p < i then p else p + 1) (if q < j then q else q + 1)

/-- West's score in `d` (size `n + 1`) if the first trick is West's `i`-th card against East's
`j`-th card and the remaining deal `d'` then has its Theorem 8.1 value. The winner of the trick
leads next: West wins iff `A i j = 1`. (With East on lead in `d'`, West's score is
`−F n (H of the swapped deal) = −F n (−H n d')`.) -/
def payD (n : Nat) (d d' : List Bool) (i j : Int) : Int :=
  if A (n + 1) d i j = 1 then 1 + F n (H n d') else -1 - F n (-H n d')

/-- With West on lead in `d` (size `n + 1`), some lead secures at least `x` against every reply. -/
def LeadGe (n : Nat) (d : List Bool) (x : Int) : Prop :=
  ∃ i : Int, 1 ≤ i ∧ i ≤ n + 1 ∧ ∀ j : Int, 1 ≤ j → j ≤ n + 1 →
    ∀ d', IsDel n d d' i j → x ≤ payD n d d' i j

/-- With East on lead in `d` (size `n + 1`), West has a reply securing at least `x` against
every lead. -/
def SecondGe (n : Nat) (d : List Bool) (x : Int) : Prop :=
  ∀ j : Int, 1 ≤ j → j ≤ n + 1 → ∃ i : Int, 1 ≤ i ∧ i ≤ n + 1 ∧
    ∀ d', IsDel n d d' i j → x ≤ payD n d d' i j

/-! The four classes of Theorem 9.1 (p. 18) on which `H = H̄ ≠ H̲`. -/

def ClassI (n : Nat) (d : List Bool) : Prop :=
  eastAce n d = false ∧ condW1 n d = false

def ClassII (n : Nat) (d : List Bool) : Prop :=
  eastAce n d = false ∧ condW1 n d = true ∧ condW2 n d = false

def ClassIII (n : Nat) (d : List Bool) : Prop :=
  eastAce n d = false ∧ condW1 n d = true ∧ condW2 n d = true ∧ condW3 n d = false

def ClassIV (n : Nat) (d : List Bool) : Prop :=
  eastAce n d = true ∧ condE1 n d = true ∧ condE2 n d = true ∧ condE3 n d = true

end W91
end Whist
