import Whist.W91.Main

/-!
# Wästlund, Theorem 10.1 (pp. 28-31): `H(D)` in a linear number of operations

Reference: J. Wästlund, *A solution of two-person single-suit whist*, Electron. J. Combin. 12
(2005), #R43. As in `Whist/Wastlund.lean`, a deal is a `List Bool` (`true` = West = the paper's
`C_i = −1`, `false` = East = `C_i = +1`), and `S(i) = C_1 + ⋯ + C_i`.

* `tArray n d : Int → Int` is the array `T[·]` after the loop of p. 30, one `foldl` over the
  cards; `tArray_eq` : it equals `T n d k` for `−n < k < n`.
* `A_eq_one_iff` (p. 31): `A_{i,j} = 1 ↔ S(i+j−1) > j − i`.
* `HF n d` computes `H` from `S`, `tArray` and running sums along the diagonals `j − i = H̲`,
  `j − i = H̄` (`runSum`, one scan each); `HF_eq` : `HF n d = H n d`.

**Operation count.** Every piece is a single left scan with `O(1)` work per card or per index:
`S` is the `scanl` of the steps `C_i` (`bridge`), `tStep` does one comparison, one array
update and one addition, `HbarsF` scans `k = −n+1..n−1` once, `Afast` is two array reads and
a comparison, `runSum` is one scan, and `segF` is two array reads. Each of conditions 2 and 3
of Theorem 9.1 is one pass over `k`, using `segF` for the two sums, so the total is `O(n)`
additions, subtractions, assignments and comparisons of numbers of size `O(n)`. (`Int → Int`
stands for the array; no formal cost model is given.) The loop also writes `T[−n]` and `T[n]`
(outside the paper's array); these cells are never read.
-/

namespace Whist
namespace Paper
namespace Linear

/-! ## 1. The T-array procedure -/

/-- Initial array: `T[k] = k + n` for `k < 0` (`T[−n+1] = 1, …, T[−1] = n − 1`) and
`T[k] = k − n` for `k ≥ 0` (`T[0] = −n, …, T[n−1] = −1`). -/
def tInit (n : Nat) (k : Int) : Int := if k < 0 then k + n else k - n

/-- One round of the loop. The state is `(S(i−1), i−1, T)`; the card is `C_i = +1` (East,
`x = false`) or `C_i = −1` (West, `x = true`). -/
def tStep (st : Int × Int × (Int → Int)) (x : Bool) : Int × Int × (Int → Int) :=
  if x then
    (st.1 - 1, st.2.1 + 1, fun k => if k = st.1 - 1 then st.2.2 k + (st.2.1 + 1) else st.2.2 k)
  else
    (st.1 + 1, st.2.1 + 1, fun k => if k = st.1 then st.2.2 k - st.2.1 else st.2.2 k)

/-- The final array. -/
def tArray (n : Nat) (d : List Bool) : Int → Int :=
  (d.foldl tStep (0, 0, tInit n)).2.2

/-- Final level of the walk started at `s`. -/
def endLvl (s : Int) (xs : List Bool) : Int := xs.foldl (fun a x => a + stepOf x) s

theorem endLvl_eq : ∀ (xs : List Bool) (s : Int),
    endLvl s xs = s + (xs.count false : Int) - (xs.count true : Int)
  | [], s => by simp [endLvl]
  | x :: xs, s => by
    have := endLvl_eq xs (s + stepOf x)
    cases x <;> simp [endLvl, stepOf] at this ⊢ <;> omega

theorem fold_eq : ∀ (xs : List Bool) (s r : Int) (a : Int → Int) (k : Int),
    (xs.foldl tStep (s, r, a)).2.2 k =
      a k + 2 * ((downFrom s xs).countP (fun x => decide (k ≤ x)) : Int)
        + (if k < s then r - s + k else 0)
        + (if k < endLvl s xs then -(xs.length : Int) - r + endLvl s xs - k else 0)
  | [], s, r, a, k => by simp only [downFrom, endLvl, List.foldl_nil, List.countP_nil, List.length_nil]; split_ifs <;> push_cast <;> omega
  | x :: xs, s, r, a, k => by
    have ih := fold_eq xs
    cases x
    · simp only [List.foldl_cons, tStep, Bool.false_eq_true, ite_false]
      rw [ih]
      have e : endLvl s (false :: xs) = endLvl (s + 1) xs := by simp [endLvl, stepOf]
      rw [e]
      simp only [downFrom, List.length_cons]
      split_ifs <;> push_cast <;> omega
    · simp only [List.foldl_cons, tStep, ite_true]
      rw [ih]
      have e : endLvl s (true :: xs) = endLvl (s - 1) xs := by simp [endLvl, stepOf, sub_eq_add_neg]
      rw [e]
      simp only [downFrom, List.length_cons, List.countP_cons]
      split_ifs <;> simp_all <;> omega

/-- **Theorem 10.1, the `T`-array procedure (p. 30).** Starting from `T[−n+1..−1] = 1..n−1`,
`T[0..n−1] = −n..−1` and looping `i = 1..2n` with
`T[S(i−1)] −= i−1` if `C_i = 1`, `T[S(i)] += i` otherwise, the final `T[k]` is the diagonal
sum `T_k` for `−n < k < n`. -/
theorem tArray_eq {n : Nat} {d : List Bool} (hd : d ∈ deals n) {k : Int}
    (hk1 : -(n : Int) ≤ k) (hk2 : k ≤ n) : tArray n d k = T n d k := by
  rw [T_eq_Tp hd hk1 hk2, tArray, fold_eq, endLvl_eq, Tp, N, downLevels]
  have h1 := (mem_deals.1 hd).2
  have h2 := count_false_of_mem_deals hd
  rw [h1, h2]
  have h3 := (mem_deals.1 hd).1
  unfold tInit
  split_ifs <;> simp_all <;> omega

/-! ## 2. `A_{i,j}` through the prefix sums -/

/-- `S(m) = C_1 + ⋯ + C_m` (`C_i = +1` for East, `−1` for West), read from the stored list
`[S(0), …, S(2n)]` (`bridge d`, built by the recursion `S(i+1) = S(i) + C_{i+1}`). -/
def S (d : List Bool) (m : Int) : Int := (bridge d).getD m.toNat 0

theorem levelsFrom_getD : ∀ (xs : List Bool) (s : Int) (m : Nat), m ≤ xs.length →
    (levelsFrom s xs).getD m 0 =
      s + ((xs.take m).count false : Int) - ((xs.take m).count true : Int)
  | [], s, m, h => by
    have : m = 0 := by simpa using h
    subst this; simp [levelsFrom]
  | x :: xs, s, 0, _ => by simp [levelsFrom]
  | x :: xs, s, m + 1, h => by
    have ih := levelsFrom_getD xs (s + stepOf x) m (by simpa using h)
    simp only [levelsFrom, List.getD_cons_succ, ih, List.take_succ_cons, List.count_cons]
    cases x <;> simp [stepOf] <;> omega

theorem S_eq (d : List Bool) {m : Nat} (h : m ≤ d.length) :
    S d m = ((d.take m).count false : Int) - ((d.take m).count true : Int) := by
  unfold S bridge
  rw [Int.toNat_natCast, levelsFrom_getD d 0 m h]; ring

theorem cardsOf_lt (p : Bool) : ∀ (xs : List Bool) (s t m : Nat), t < (cardsOf p s xs).length →
    ((cardsOf p s xs).getD t 0 < s + m ↔ t < (xs.take m).count p)
  | [], s, t, m, h => by simp [cardsOf] at h
  | x :: xs, s, t, m, h => by
    cases m with
    | zero =>
      have := mem_cardsOf_ge (getD_mem h)
      simp only [List.take_zero, List.count_nil]; omega
    | succ m =>
      by_cases hx : x = p
      · subst hx
        simp only [cardsOf, ite_true, List.take_succ_cons, List.count_cons, beq_self_eq_true] at h ⊢
        cases t with
        | zero => simp
        | succ t =>
          simp only [List.getD_cons_succ, List.length_cons] at h ⊢
          have := cardsOf_lt x xs (s + 1) t m (by omega)
          rw [show s + (m + 1) = s + 1 + m by omega]; omega
      · simp only [cardsOf, hx, ite_false, List.take_succ_cons, List.count_cons] at h ⊢
        have := cardsOf_lt p xs (s + 1) t m h
        have hb : (x == p) = false := by simpa using hx
        simp only [hb, Bool.false_eq_true, ite_false, add_zero]
        rw [show s + (m + 1) = s + 1 + m by omega]; omega

theorem A_cases {n : Nat} {d : List Bool} (hd : d ∈ deals n) {i j : Int} (hi1 : 1 ≤ i)
    (hi2 : i ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n) :
    (A n d i j = 1 ∧ j - i < S d (i + j - 1)) ∨ (A n d i j = -1 ∧ S d (i + j - 1) < j - i) := by
  obtain ⟨hlen, hcnt⟩ := mem_deals.1 hd
  have hcf := count_false_of_mem_deals hd
  obtain ⟨i', rfl⟩ : ∃ i' : Nat, i = (i' : Int) + 1 := ⟨(i - 1).toNat, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j' : Nat, j = (j' : Int) + 1 := ⟨(j - 1).toNat, by omega⟩
  have hm : (((i' : Int) + 1) + ((j' : Int) + 1) - 1).toNat = i' + j' + 1 := by omega
  have hS : S d (((i' : Int) + 1) + ((j' : Int) + 1) - 1) =
      (((d.take (i' + j' + 1)).count false : Nat) : Int) -
        (((d.take (i' + j' + 1)).count true : Nat) : Int) := by
    have := S_eq d (m := i' + j' + 1) (by omega)
    rw [show ((i' : Int) + 1) + ((j' : Int) + 1) - 1 = ((i' + j' + 1 : Nat) : Int) by push_cast; ring]
    exact this
  have hsum := count_true_add_count_false (d.take (i' + j' + 1))
  rw [List.length_take] at hsum
  have hw := cardsOf_lt true d 1 i' (i' + j' + 1) (by rw [length_cardsOf]; omega)
  have he := cardsOf_lt false d 1 j' (i' + j' + 1) (by rw [length_cardsOf]; omega)
  have hW : wCard d ((i' : Int) + 1) = (cardsOf true 1 d).getD i' 0 := by simp [wCard, leaderHand]
  have hE : eCard d ((j' : Int) + 1) = (cardsOf false 1 d).getD j' 0 := by simp [eCard, followerHand]
  rw [hS]
  by_cases hc : j' < (d.take (i' + j' + 1)).count false
  · left
    refine ⟨A_eq_one hi1 hi2 hj1 hj2 ?_, by omega⟩
    rw [hW, hE]
    have := he.2 hc
    have : ¬ (cardsOf true 1 d).getD i' 0 < 1 + (i' + j' + 1) := fun h => by
      have := hw.1 h; omega
    omega
  · right
    refine ⟨?_, by omega⟩
    have hne := wCard_ne_eCard hd hi1 hi2 hj1 hj2
    have h1 : ¬ (cardsOf false 1 d).getD j' 0 < 1 + (i' + j' + 1) := fun h => hc (he.1 h)
    have h2 : (cardsOf true 1 d).getD i' 0 < 1 + (i' + j' + 1) := hw.2 (by omega)
    have := A_eq_neg_one (n := n) (d := d) hi1 hi2 hj1 hj2 (by rw [hW, hE]; omega)
    exact this

/-- **p. 31.** `A_{i,j} = 1` iff `S(i+j−1) > j − i`. -/
theorem A_eq_one_iff {n : Nat} {d : List Bool} (hd : d ∈ deals n) {i j : Int} (hi1 : 1 ≤ i)
    (hi2 : i ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n) :
    A n d i j = 1 ↔ j - i < S d (i + j - 1) := by
  rcases A_cases hd hi1 hi2 hj1 hj2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- **p. 31.** `A_{i,j} = −1` iff `S(i+j−1) < j − i` (and `S(i+j−1) ≠ j − i`). -/
theorem A_eq_neg_one_iff {n : Nat} {d : List Bool} (hd : d ∈ deals n) {i j : Int} (hi1 : 1 ≤ i)
    (hi2 : i ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n) :
    A n d i j = -1 ↔ S d (i + j - 1) < j - i := by
  rcases A_cases hd hi1 hi2 hj1 hj2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-! ## 3. One pass for `H` -/

/-- `A_{i,j}` computed from the stored prefix sums `S`. -/
def Afast (n : Nat) (d : List Bool) (i j : Int) : Int :=
  if 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n then (if j - i < S d (i + j - 1) then 1 else -1) else 0

theorem A_eq_Afast {n : Nat} {d : List Bool} (hd : d ∈ deals n) (i j : Int) :
    A n d i j = Afast n d i j := by
  unfold Afast
  by_cases h : 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n
  · obtain ⟨h1, h2, h3, h4⟩ := h
    rcases A_cases hd h1 h2 h3 h4 with ⟨e, c⟩ | ⟨e, c⟩
    · simp [e, c, h1, h2, h3, h4]
    · have : ¬ (j - i < S d (i + j - 1)) := by omega
      simp [e, this, h1, h2, h3, h4]
  · simp only [h, ite_false]; exact W91.A_out h

/-- The running-sum array `[R(0), …, R(n)]`, `R(m) = f 1 + ⋯ + f m`, by one left scan. -/
def preFrom (f : Int → Int) : Int → Int → Nat → List Int
  | acc, _, 0 => [acc]
  | acc, i, c + 1 => acc :: preFrom f (acc + f i) (i + 1) c

def runSum (f : Int → Int) (n : Nat) : List Int := preFrom f 0 1 n

theorem preFrom_getD (f : Int → Int) : ∀ (c : Nat) (acc i : Int) (m : Nat), m ≤ c →
    (preFrom f acc i c).getD m 0 = acc + sumFrom f i m
  | 0, acc, i, m, h => by
    have : m = 0 := by omega
    subst this; simp [preFrom, sumFrom]
  | c + 1, acc, i, 0, _ => by simp [preFrom, sumFrom]
  | c + 1, acc, i, m + 1, h => by
    simp only [preFrom, List.getD_cons_succ, sumFrom]
    rw [preFrom_getD f c _ _ m (by omega)]; ring

/-- `Σ_{i=a}^{b} f i` from the running sums, for `a ≥ 1`: two array reads. -/
def segF (R : List Int) (n : Nat) (a b : Int) : Int :=
  R.getD (min (max b (a - 1)) n).toNat 0 - R.getD (min (a - 1) n).toNat 0

theorem segF_eq {f : Int → Int} {n : Nat} (hf : ∀ i : Int, ¬ (1 ≤ i ∧ i ≤ n) → f i = 0) {a b : Int}
    (ha : 1 ≤ a) : segF (runSum f n) n a b = isum a b f := by
  have key : ∀ x : Nat, (runSum f n).getD (min x n) 0 = sumFrom f 1 x := by
    intro x
    unfold runSum
    rw [preFrom_getD f n 0 1 _ (by omega), zero_add]
    by_cases h : x ≤ n
    · rw [min_eq_left h]
    · have hz : sumFrom f (1 + (n : Int)) (x - n) = 0 :=
        sumFrom_eq_zero fun i h1 h2 => hf i (by omega)
      rw [min_eq_right (by omega), show x = n + (x - n) by omega, sumFrom_add, hz, add_zero]
  unfold segF
  have e1 : (min (max b (a - 1)) n).toNat = min (max b (a - 1)).toNat n := by omega
  have e2 : (min (a - 1) n).toNat = min (a - 1).toNat n := by omega
  rw [e1, e2, key, key]
  by_cases hb : a - 1 ≤ b
  · have : (max b (a - 1)).toNat = (a - 1).toNat + (b + 1 - a).toNat := by omega
    rw [this, sumFrom_add]
    have : (1 : Int) + ((a - 1).toNat : Int) = a := by omega
    rw [this]; unfold isum; ring
  · rw [isum_of_lt (by omega), max_eq_right (by omega)]; ring

/-- `(H̲, H̄)` from the array `T[·]` and the prefix sums only. -/
def HbarsF (n : Nat) (d : List Bool) : Int × Int :=
  if (n : Int) - 1 < S d n then (n, n)
  else if S d n < 1 - (n : Int) then (-n, -n)
  else
    match (intRange (-n + 1) (n - 1)).find? (fun k => tArray n d k == 0) with
    | some k => (k, k)
    | none =>
      match (intRange (-n + 1) (n - 2)).find?
          (fun k => 0 < tArray n d k && tArray n d (k + 1) < 0) with
      | some k => (k, k + 1)
      | none => (0, 0)

/-- East holds the ace iff `A_{n,n} = −1` iff `S(2n−1) < 0`. -/
def eastAceF (n : Nat) (d : List Bool) : Bool := decide (S d (2 * n - 1) < 0)

/-- Theorem 9.1, East holds the ace: condition 2 from the running sums of `A_{i,i+H̄}`. -/
def condE2F (n : Nat) (d : List Bool) (hi : Int) : Bool :=
  decide (0 ≤ segF (runSum (fun i => Afast n d i (i + hi)) n) n 2 (n - 1 - hi))

/-- Condition 3, East holds the ace. -/
def condE3F (n : Nat) (d : List Bool) (lo hi : Int) : Bool :=
  (intRange 1 n).any fun k =>
    decide (0 < segF (runSum (fun i => Afast n d i (i + lo)) n) n 2 (2 * k)) &&
    decide (0 < segF (runSum (fun i => Afast n d i (i + hi)) n) n (2 * k + 1) (n - hi - 1))

/-- Condition 2, West holds the ace. -/
def condW2F (n : Nat) (d : List Bool) (lo : Int) : Bool :=
  decide (segF (runSum (fun i => Afast n d (i - lo) i) n) n 2 (n - 1 + lo) ≤ 0)

/-- Condition 3, West holds the ace. -/
def condW3F (n : Nat) (d : List Bool) (lo hi : Int) : Bool :=
  (intRange 1 n).any fun k =>
    decide (segF (runSum (fun i => Afast n d (i - hi) i) n) n 2 (2 * k) < 0) &&
    decide (segF (runSum (fun i => Afast n d (i - lo) i) n) n (2 * k + 1) (n + lo - 1) < 0)

/-- `H(D)` from `S`, the array `T[·]`, and running sums along the two diagonals. -/
def HF (n : Nat) (d : List Bool) : Int :=
  if (HbarsF n d).1 = (HbarsF n d).2 then (HbarsF n d).1
  else if eastAceF n d then
    (if decide (0 ≤ (HbarsF n d).2) && condE2F n d (HbarsF n d).2 &&
        condE3F n d (HbarsF n d).1 (HbarsF n d).2 then (HbarsF n d).2 else (HbarsF n d).1)
  else
    (if decide ((HbarsF n d).1 ≤ 0) && condW2F n d (HbarsF n d).1 &&
        condW3F n d (HbarsF n d).1 (HbarsF n d).2 then (HbarsF n d).1 else (HbarsF n d).2)

theorem find?_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) →
    l.find? p = l.find? q
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.find?_cons, h x List.mem_cons_self]
    rw [find?_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem any_congr_mem {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) →
    l.any p = l.any q
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.any_cons, h x List.mem_cons_self]
    rw [any_congr_mem (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem S_zero (d : List Bool) : S d 0 = 0 := by
  cases d <;> simp [S, bridge, levelsFrom]

theorem allWestHigh_iff {n : Nat} {d : List Bool} (hd : d ∈ deals n) :
    allWestHigh d = true ↔ (n : Int) - 1 < S d n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : d = [] := List.eq_nil_of_length_eq_zero (by simpa using (mem_deals.1 hd).1)
    subst this
    simp [allWestHigh, leaderHand, cardsOf, S_zero]
  · have e : (1 : Int) + n - 1 = n := by ring
    constructor
    · intro h
      have := (A_eq_one_iff hd (i := 1) (j := n) le_rfl (by omega) (by omega) le_rfl).1
        (A_top_of_allWestHigh hd hn h)
      rwa [e, show (n : Int) - 1 = n - 1 from rfl] at this
    · intro h
      by_contra hc
      have h1 := A_top_of_not_allWestHigh hd hn (by simpa using hc)
      have := (A_eq_neg_one_iff hd (i := 1) (j := n) le_rfl (by omega) (by omega) le_rfl).1 h1
      rw [e] at this; omega

theorem allEastHigh_iff {n : Nat} {d : List Bool} (hd : d ∈ deals n) :
    allEastHigh d = true ↔ S d n < 1 - (n : Int) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : d = [] := List.eq_nil_of_length_eq_zero (by simpa using (mem_deals.1 hd).1)
    subst this
    simp [allEastHigh, followerHand, cardsOf, S_zero]
  · have e : (n : Int) + 1 - 1 = n := by ring
    constructor
    · intro h
      have := (A_eq_neg_one_iff hd (i := n) (j := 1) (by omega) le_rfl le_rfl (by omega)).1
        (A_bot_of_allEastHigh hd hn h)
      rwa [e] at this
    · intro h
      by_contra hc
      have h1 := A_bot_of_not_allEastHigh hd hn (by simpa using hc)
      have := (A_eq_one_iff hd (i := n) (j := 1) (by omega) le_rfl le_rfl (by omega)).1 h1
      rw [e] at this; omega

theorem HbarsF_eq {n : Nat} {d : List Bool} (hd : d ∈ deals n) : HbarsF n d = Hbars n d := by
  have hW := allWestHigh_iff hd
  have hE := allEastHigh_iff hd
  have hT1 : (intRange (-(n : Int) + 1) (n - 1)).find? (fun k => tArray n d k == 0) =
      (intRange (-(n : Int) + 1) (n - 1)).find? (fun k => T n d k == 0) :=
    find?_congr fun k hk => by
      have := mem_intRange.1 hk
      rw [tArray_eq hd (by omega : -(n : Int) ≤ k) (by omega)]
  have hT2 : (intRange (-(n : Int) + 1) (n - 2)).find?
        (fun k => 0 < tArray n d k && tArray n d (k + 1) < 0) =
      (intRange (-(n : Int) + 1) (n - 2)).find? (fun k => 0 < T n d k && T n d (k + 1) < 0) :=
    find?_congr fun k hk => by
      have := mem_intRange.1 hk
      rw [tArray_eq hd (by omega : -(n : Int) ≤ k) (by omega),
        tArray_eq hd (by omega : -(n : Int) ≤ k + 1) (by omega)]
  unfold HbarsF Hbars
  by_cases w : allWestHigh d = true
  · have := hW.1 w; simp [w, this]
  · have w' : allWestHigh d = false := by simpa using w
    have nw : ¬ (n : Int) - 1 < S d n := fun h => w (hW.2 h)
    by_cases e : allEastHigh d = true
    · have := hE.1 e; simp [w', e, this, nw]
    · have e' : allEastHigh d = false := by simpa using e
      have ne : ¬ S d n < 1 - (n : Int) := fun h => e (hE.2 h)
      simp only [w', e', nw, ne, hT1, hT2]
      simp
      rfl

theorem eastAceF_eq {n : Nat} {d : List Bool} (hd : d ∈ deals n) (hn : 1 ≤ n) :
    eastAceF n d = eastAce n d := by
  have e : (n : Int) + n - 1 = 2 * n - 1 := by ring
  have h1 := A_eq_one_iff hd (i := n) (j := n) (by omega) le_rfl (by omega) le_rfl
  have h2 := A_eq_neg_one_iff hd (i := n) (j := n) (by omega) le_rfl (by omega) le_rfl
  have h3 := W91.eastAce_iff hd hn
  rw [e] at h1 h2
  unfold eastAceF
  cases h : eastAce n d
  · have : ¬ A n d n n = -1 := fun h' => by simp [h3.2 h'] at h
    have h4 := (A_cases hd (i := n) (j := n) (by omega) le_rfl (by omega) le_rfl)
    simp; omega
  · have := h3.1 h
    simp; omega

theorem seg_diag {n : Nat} {d : List Bool} (hd : d ∈ deals n) (h a b : Int) (ha : 1 ≤ a) :
    segF (runSum (fun i => Afast n d i (i + h)) n) n a b =
      isum a b (fun i => A n d i (i + h)) := by
  rw [segF_eq (fun i hi => by unfold Afast; rw [ite_eq_right fun h => hi ⟨h.1, h.2.1⟩]) ha]
  unfold isum; congr 1; funext i; exact (A_eq_Afast hd _ _).symm

theorem seg_diag' {n : Nat} {d : List Bool} (hd : d ∈ deals n) (h a b : Int) (ha : 1 ≤ a) :
    segF (runSum (fun i => Afast n d (i - h) i) n) n a b =
      isum a b (fun i => A n d (i - h) i) := by
  rw [segF_eq (fun i hi => by unfold Afast; rw [ite_eq_right fun h => hi ⟨h.2.2.1, h.2.2.2⟩]) ha]
  unfold isum; congr 1; funext i; exact (A_eq_Afast hd _ _).symm

theorem condE2_eq {n : Nat} {d : List Bool} (hd : d ∈ deals n) :
    condE2 n d = condE2F n d (Hhi n d) := by
  simp only [condE2, condE2F, seg_diag hd _ _ _ (by norm_num : (1 : Int) ≤ 2)]

theorem condE3_eq {n : Nat} {d : List Bool} (hd : d ∈ deals n) :
    condE3 n d = condE3F n d (Hlo n d) (Hhi n d) := by
  unfold condE3 condE3F
  refine any_congr_mem fun k hk => ?_
  have := mem_intRange.1 hk
  rw [seg_diag hd _ _ _ (by norm_num : (1 : Int) ≤ 2), seg_diag hd _ _ _ (by omega)]

theorem condW2_eq {n : Nat} {d : List Bool} (hd : d ∈ deals n) :
    condW2 n d = condW2F n d (Hlo n d) := by
  simp only [condW2, condW2F, seg_diag' hd _ _ _ (by norm_num : (1 : Int) ≤ 2)]

theorem condW3_eq {n : Nat} {d : List Bool} (hd : d ∈ deals n) :
    condW3 n d = condW3F n d (Hlo n d) (Hhi n d) := by
  unfold condW3 condW3F
  refine any_congr_mem fun k hk => ?_
  have := mem_intRange.1 hk
  rw [seg_diag' hd _ _ _ (by norm_num : (1 : Int) ≤ 2), seg_diag' hd _ _ _ (by omega)]

/-- **Theorem 10.1 (p. 31).** `H(D)` is obtained from the prefix sums `S`, the array `T[·]` of
`tArray` (hence `H̲, H̄`), the matrix entries on the diagonals `j − i = H̲, H̄` via
`A_{i,j} = 1 ↔ S(i+j−1) > j − i`, and their running sums (`segF`), exactly as in Theorem 9.1. -/
theorem HF_eq {n : Nat} {d : List Bool} (hd : d ∈ deals n) : HF n d = H n d := by
  have hb := HbarsF_eq hd
  have h1 : (HbarsF n d).1 = Hlo n d := by rw [hb]; rfl
  have h2 : (HbarsF n d).2 = Hhi n d := by rw [hb]; rfl
  unfold HF H
  rw [h1, h2]
  by_cases hq : Hlo n d = Hhi n d
  · simp [hq]
  · have hn : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : d = [] := List.eq_nil_of_length_eq_zero (by simpa using (mem_deals.1 hd).1)
        subst this; exact absurd (by decide) hq
      · exact hn
    simp only [hq, ite_false, eastAceF_eq hd hn, condE1, condW1, condE2_eq hd, condE3_eq hd,
      condW2_eq hd, condW3_eq hd]

/-- With Theorems 8.1 + 9.1 (`W91.value`): the value of every deal is `F n (HF n d)`. -/
theorem value_HF {n : Nat} {d : List Bool} (hd : d ∈ deals n) :
    V n (leaderHand d) (followerHand d) = W91.F n (HF n d) := by
  rw [HF_eq hd]; exact W91.value n d hd

end Linear
end Paper
end Whist
