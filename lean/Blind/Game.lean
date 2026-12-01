/-!
# The two-player card game, defined directly from the rules

L and R each hold `n` cards (natural numbers, all distinct). The leader of a
trick plays any card from hand, then the other player plays any card from hand;
the higher card wins the trick and its owner leads the next trick. L leads the
first trick. After `n` tricks the score is (tricks won by L) − (tricks won by R).
L maximizes the score, R minimizes it, with full information.

Hands are plain lists; every card in hand is a legal play (no shortcuts).
-/

namespace Blind

/-- Every way to play one card from a hand: the card played and the rest of the hand. -/
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | c :: cs => (c, cs) :: (picks cs).map (fun p => (p.1, c :: p.2))

/-- Best value over a list of options: the maximum if `maximize`, else the minimum.
The empty case (no card to play) never arises in a legal position. -/
def best (maximize : Bool) : List Int → Int
  | [] => 0
  | x :: xs => xs.foldl (if maximize then max else min) x

/-- `val k lLeads l r`: value (L's tricks − R's tricks) of the remaining `k` tricks
under optimal play, when L holds `l`, R holds `r`, and `lLeads` says whether L
leads the next trick. -/
def val : Nat → Bool → List Nat → List Nat → Int
  | 0, _, _, _ => 0
  | k + 1, true, l, r =>
      -- L leads card `a`, then R answers with card `b`.
      best true ((picks l).map fun (a, l') =>
        best false ((picks r).map fun (b, r') =>
          if a > b then 1 + val k true l' r' else -1 + val k false l' r'))
  | k + 1, false, l, r =>
      -- R leads card `b`, then L answers with card `a`.
      best false ((picks r).map fun (b, r') =>
        best true ((picks l).map fun (a, l') =>
          if a > b then 1 + val k true l' r' else -1 + val k false l' r'))

/-- The optimal score with L holding `l`, R holding `r`, L to lead,
playing `l.length` tricks. -/
def S (l r : List Nat) : Int := val l.length true l r

/-- All ways to choose `k` elements of `xs` for L, the rest going to R. -/
def splits : Nat → List Nat → List (List Nat × List Nat)
  | 0, xs => [([], xs)]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
      (splits k xs).map (fun p => (x :: p.1, p.2)) ++
      (splits (k + 1) xs).map (fun p => (p.1, x :: p.2))

/-- All deals of cards `1..2n`, `n` to each player. -/
def deals (n : Nat) : List (List Nat × List Nat) := splits n (List.range' 1 (2 * n))

/-- Sum of `S` over all deals of `1..2n`. -/
def sumS (n : Nat) : Int := ((deals n).map fun d => S d.1 d.2).foldl (· + ·) 0

end Blind
