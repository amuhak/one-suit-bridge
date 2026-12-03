import Whist.Limit.Defs

/-!
# Splitting a walk at the edge `{0, 1}` (`proof/L6.md` §1, structure of `W_d`)

`w` starts with an up-step from `0` and down-crosses `{0, 1}` exactly `k` times:
`w = (+) E_1 (−) F_1 (+) E_2 (−) F_2 ⋯ (+) E_k (−) F_k`, the `E_i` Dyck paths above level `1`,
the `F_i` negated Dyck paths below `0`. Send each step taken from a level `≥ 1` to a first list
and each step taken from a level `≤ 0` to a second list. The first list is
`E_1 (−) ⋯ E_k (−)`, which is `k`-good with `U = N_0 − k` up-steps; the second is
`(+) F_1 ⋯ (+) F_k`, and `map not (rotate 1 ·)` of it is `k`-good with `V = n − k − U`
up-steps. `w` is recovered by merging (from level `≥ 1` take from the first list, else from the
second), so the map is injective.
-/

namespace Whist.Limit
open Whist

namespace Split

/-- Steps taken from a level `≥ 1` go to the first list, the others to the second. -/
def split : Int → List Bool → List Bool × List Bool
  | _, [] => ([], [])
  | s, x :: xs =>
    if 1 ≤ s then (x :: (split (s + stepOf x) xs).1, (split (s + stepOf x) xs).2)
    else ((split (s + stepOf x) xs).1, x :: (split (s + stepOf x) xs).2)

/-- Inverse of `split`: at level `≥ 1` pop from the first list, else from the second. -/
def merge (s : Int) (a b : List Bool) : List Bool :=
  if 1 ≤ s then
    match a with
    | [] => []
    | x :: a' => x :: merge (s + stepOf x) a' b
  else
    match b with
    | [] => []
    | x :: b' => x :: merge (s + stepOf x) a b'
termination_by a.length + b.length

theorem merge_split : ∀ (w : List Bool) (s : Int),
    merge s (split s w).1 (split s w).2 = w
  | [], s => by simp [split, merge]
  | x :: xs, s => by
    by_cases h : 1 ≤ s
    · rw [split]
      simp only [h, ↓reduceIte]
      rw [merge.eq_def]
      simp only [h, ↓reduceIte, merge_split xs]
    · rw [split]
      simp only [h, ↓reduceIte]
      rw [merge.eq_def]
      simp only [h, ↓reduceIte, merge_split xs]

theorem psum_cons (x : Bool) (l : List Bool) : psum (x :: l) = stepOf x + psum l := by
  simp [psum]

theorem psum_append (a b : List Bool) : psum (a ++ b) = psum a + psum b := by
  simp [psum]

theorem psum_map_not : ∀ l : List Bool, psum (l.map not) = - psum l
  | [] => by simp [psum]
  | x :: l => by
    rw [List.map_cons, psum_cons, psum_cons, psum_map_not l]
    cases x <;> simp [stepOf] <;> omega

theorem psum_eq_count : ∀ l : List Bool, psum l = (l.count false : Int) - (l.count true : Int)
  | [] => by simp [psum]
  | x :: l => by
    rw [psum_cons, psum_eq_count l]
    cases x <;> simp [stepOf, List.count_cons] <;> omega

theorem count_add_count : ∀ l : List Bool, l.count false + l.count true = l.length
  | [] => by simp
  | x :: l => by
    have := count_add_count l
    cases x <;> simp [List.count_cons] <;> omega

theorem downFrom_append : ∀ (p q : List Bool) (s : Int),
    downFrom s (p ++ q) = downFrom s p ++ downFrom (s + psum p) q
  | [], q, s => by simp [downFrom, psum]
  | x :: p, q, s => by
    have e : s + psum (x :: p) = s + stepOf x + psum p := by rw [psum_cons]; omega
    rw [e, List.cons_append]
    cases x <;> simp [downFrom, downFrom_append p q, stepOf, sub_eq_add_neg]

theorem split_append : ∀ (p q : List Bool) (s : Int),
    split s (p ++ q) = ((split s p).1 ++ (split (s + psum p) q).1,
      (split s p).2 ++ (split (s + psum p) q).2)
  | [], q, s => by simp [split, psum]
  | x :: p, q, s => by
    have e : s + psum (x :: p) = s + stepOf x + psum p := by rw [psum_cons]; omega
    rw [e, List.cons_append]
    by_cases h : 1 ≤ s
    · simp [split, h, split_append p q]
    · simp [split, h, split_append p q]

theorem psum_split_add : ∀ (w : List Bool) (s : Int),
    psum (split s w).1 + psum (split s w).2 = psum w
  | [], s => by simp [split, psum]
  | x :: xs, s => by
    have ih := psum_split_add xs (s + stepOf x)
    by_cases h : 1 ≤ s
    · rw [split]; simp only [h, ↓reduceIte, psum_cons]; omega
    · rw [split]; simp only [h, ↓reduceIte, psum_cons]; omega

theorem count_split_add (a : Bool) : ∀ (w : List Bool) (s : Int),
    (split s w).1.count a + (split s w).2.count a = w.count a
  | [], s => by simp [split]
  | x :: xs, s => by
    have ih := count_split_add a xs (s + stepOf x)
    by_cases h : 1 ≤ s
    · rw [split]; simp only [h, ↓reduceIte, List.count_cons]; omega
    · rw [split]; simp only [h, ↓reduceIte, List.count_cons]; omega

theorem psum_split_fst : ∀ (w : List Bool) (s : Int),
    psum (split s w).1 =
      max (s + psum w - 1) 0 - max (s - 1) 0 - ((downFrom s w).count 0 : Int)
  | [], s => by simp [split, psum, downFrom]
  | x :: xs, s => by
    have ih := psum_split_fst xs (s + stepOf x)
    by_cases h : 1 ≤ s
    · rw [split]; simp only [h, ↓reduceIte, psum_cons, ih]
      cases x <;> simp [downFrom, stepOf, List.count_cons, sub_eq_add_neg] <;>
        first | omega | (split_ifs <;> omega)
    · rw [split]; simp only [h, ↓reduceIte, psum_cons, ih]
      cases x <;> simp [downFrom, stepOf, List.count_cons, sub_eq_add_neg] <;>
        first | omega | (split_ifs <;> omega)

theorem count_true_split_fst : ∀ (w : List Bool) (s : Int),
    (split s w).1.count true = (downFrom s w).countP (fun x => decide (0 ≤ x))
  | [], s => by simp [split, downFrom]
  | x :: xs, s => by
    have ih := count_true_split_fst xs (s + stepOf x)
    by_cases h : 1 ≤ s
    · rw [split]; simp only [h, ↓reduceIte, List.count_cons]
      cases x <;> simp_all [downFrom, stepOf, sub_eq_add_neg] <;> omega
    · rw [split]; simp only [h, ↓reduceIte]
      cases x <;> simp_all [downFrom, stepOf, sub_eq_add_neg] <;> omega

/-- A walk that is at a level `≥ 1` (or takes a first-list step) and ends at a level `≤ 0`
steps down to `0` at least once. -/
theorem exists_down : ∀ (q : List Bool) (s : Int),
    (1 ≤ s ∨ (split s q).1 ≠ []) → s + psum q ≤ 0 → 0 ∈ downFrom s q
  | [], s => by
    intro h1 h2
    simp [split, psum] at h1 h2
    omega
  | x :: xs, s => by
    intro h1 h2
    rw [psum_cons] at h2
    have e1 : stepOf true = -1 := rfl
    have e0 : stepOf false = 1 := rfl
    have h2' : s + stepOf x + psum xs ≤ 0 := by omega
    have ih := exists_down xs (s + stepOf x)
    by_cases h : 1 ≤ s
    · cases x
      · have := ih (Or.inl (by omega)) h2'
        simpa [downFrom, stepOf] using this
      · by_cases h3 : s = 1
        · subst h3; simp [downFrom]
        · have := ih (Or.inl (by omega)) h2'
          simp [downFrom, stepOf, sub_eq_add_neg] at this ⊢
          tauto
    · have h1' : (split (s + stepOf x) xs).1 ≠ [] := by
        rw [split] at h1; simp only [h, ↓reduceIte, false_or] at h1; exact h1
      have := ih (Or.inr h1') h2'
      cases x
      · simpa [downFrom, stepOf] using this
      · simp [downFrom, stepOf, sub_eq_add_neg] at this ⊢
        tauto

theorem take_fst : ∀ (w : List Bool) (s : Int) (t : Nat), t < (split s w).1.length →
    ∃ p q, w = p ++ q ∧ (split s w).1.take t = (split s p).1 ∧
      (split (s + psum p) q).1 ≠ []
  | [], s, t => by simp [split]
  | x :: xs, s, t => by
    intro ht
    by_cases h : 1 ≤ s
    · rw [split] at ht ⊢
      simp only [h, ↓reduceIte, List.length_cons] at ht ⊢
      cases t with
      | zero => exact ⟨[], x :: xs, by simp, by simp [split], by simp [split, h, psum]⟩
      | succ t =>
        obtain ⟨p, q, hw, h1, h2⟩ := take_fst xs (s + stepOf x) t (by omega)
        refine ⟨x :: p, q, by simp [hw], ?_, ?_⟩
        · rw [split]; simp only [h, ↓reduceIte, List.take_succ_cons, h1]
        · rw [psum_cons, ← add_assoc]; exact h2
    · rw [split] at ht ⊢
      simp only [h, ↓reduceIte] at ht ⊢
      obtain ⟨p, q, hw, h1, h2⟩ := take_fst xs (s + stepOf x) t ht
      refine ⟨x :: p, q, by simp [hw], ?_, ?_⟩
      · rw [split]; simp only [h, ↓reduceIte, h1]
      · rw [psum_cons, ← add_assoc]; exact h2

theorem take_snd : ∀ (w : List Bool) (s : Int) (t : Nat), t ≤ (split s w).2.length →
    ∃ p q, w = p ++ q ∧ (split s w).2.take t = (split s p).2
  | [], s, t => by
    intro ht
    simp [split] at ht
    subst ht
    exact ⟨[], [], by simp, by simp [split]⟩
  | x :: xs, s, t => by
    intro ht
    by_cases h : 1 ≤ s
    · rw [split] at ht ⊢
      simp only [h, ↓reduceIte] at ht ⊢
      obtain ⟨p, q, hw, h1⟩ := take_snd xs (s + stepOf x) t ht
      refine ⟨x :: p, q, by simp [hw], ?_⟩
      rw [split]; simp only [h, ↓reduceIte, h1]
    · rw [split] at ht ⊢
      simp only [h, ↓reduceIte, List.length_cons] at ht ⊢
      cases t with
      | zero => exact ⟨[], x :: xs, by simp, by simp [split]⟩
      | succ t =>
        obtain ⟨p, q, hw, h1⟩ := take_snd xs (s + stepOf x) t (by omega)
        refine ⟨x :: p, q, by simp [hw], ?_⟩
        rw [split]; simp only [h, ↓reduceIte, List.take_succ_cons, h1]

theorem good_iff (k : Nat) (y : List Bool) :
    good k y = true ↔
      psum y = -(k : Int) ∧ ∀ t < y.length, -(k : Int) < psum (y.take t) := by
  simp [good, List.all_eq_true]

theorem count_map_not (a : Bool) : ∀ l : List Bool, (l.map not).count a = l.count (!a)
  | [] => by simp
  | x :: l => by
    rw [List.map_cons, List.count_cons, List.count_cons, count_map_not a l]
    cases a <;> cases x <;> simp

theorem good_fst (k : Nat) (w : List Bool) (hw : psum w = 0)
    (hD : (downFrom 0 w).count 0 = k) :
    psum (split 0 w).1 = -(k : Int) ∧
      ∀ t < (split 0 w).1.length, -(k : Int) < psum ((split 0 w).1.take t) := by
  refine ⟨?_, ?_⟩
  · rw [psum_split_fst, hD, hw]; omega
  · intro t ht
    obtain ⟨p, q, hpq, h1, h2⟩ := take_fst w 0 t ht
    rw [h1, psum_split_fst]
    have hq := exists_down q (0 + psum p) (Or.inr h2) (by
      have := psum_append p q
      rw [← hpq] at this; omega)
    have hq' := List.count_pos_iff.2 hq
    have hc : (downFrom 0 w).count 0 =
        (downFrom 0 p).count 0 + (downFrom (0 + psum p) q).count 0 := by
      rw [hpq, downFrom_append, List.count_append]
    omega

theorem snd_prefix (k : Nat) (w : List Bool) (hw : psum w = 0)
    (hD : (downFrom 0 w).count 0 = k) :
    ∀ t ≤ (split 0 w).2.length, psum ((split 0 w).2.take t) ≤ k := by
  intro t ht
  obtain ⟨p, q, hpq, h1⟩ := take_snd w 0 t ht
  rw [h1]
  have h3 := psum_split_add p 0
  have h4 := psum_split_fst p 0
  have hc : (downFrom 0 w).count 0 =
      (downFrom 0 p).count 0 + (downFrom (0 + psum p) q).count 0 := by
    rw [hpq, downFrom_append, List.count_append]
  have hs := psum_append p q
  rw [← hpq] at hs
  by_cases hp : 1 ≤ psum p
  · have hq := exists_down q (0 + psum p) (Or.inl (by omega)) (by omega)
    have hq' := List.count_pos_iff.2 hq
    omega
  · omega

theorem good_snd (k : Nat) (r : List Bool) (hps : psum (false :: r) = k)
    (hpre : ∀ t ≤ (false :: r).length, psum ((false :: r).take t) ≤ k) :
    good k (((false :: r).rotate 1).map not) = true := by
  have hrot : (false :: r).rotate 1 = r ++ [false] := by simp
  rw [hrot, List.map_append, good_iff]
  rw [psum_cons] at hps
  refine ⟨?_, ?_⟩
  · have hf : psum ([false].map not) = -1 := by simp [psum, stepOf]
    have e : stepOf false = 1 := rfl
    rw [psum_append, psum_map_not, hf]; omega
  · intro t ht
    simp only [List.length_append, List.length_map, List.length_singleton] at ht
    have h1 := hpre (t + 1) (by simp; omega)
    rw [List.take_succ_cons, psum_cons] at h1
    rw [List.take_append_of_le_length (by simp; omega), ← List.map_take, psum_map_not]
    have : stepOf false = 1 := rfl
    omega

theorem core (n k U : Nat) (w : List Bool) (hw : w ∈ deals n) (h : w.head? = some false)
    (hD : D w 0 = k) (hN : N w 0 = k + U) :
    good k (split 0 w).1 = true ∧ (split 0 w).1.length = 2 * U + k ∧
      (split 0 w).1.count false = U ∧
      good k (((split 0 w).2.rotate 1).map not) = true ∧
      (((split 0 w).2.rotate 1).map not).length = 2 * (n - k - U) + k ∧
      (((split 0 w).2.rotate 1).map not).count false = n - k - U := by
  obtain ⟨hlen, hcnt⟩ := mem_deals.1 hw
  have hps : psum w = 0 := by
    rw [psum_eq_count]; have := count_add_count w; omega
  have hD' : (downFrom 0 w).count 0 = k := hD
  obtain ⟨g1, g2⟩ := good_fst k w hps hD'
  have hy1 := (psum_eq_count (split 0 w).1)
  have hN' : (split 0 w).1.count true = k + U := by
    rw [count_true_split_fst]; exact hN
  have hl1 := count_add_count (split 0 w).1
  have hsplit := count_split_add true w 0
  have hsum := psum_split_add w 0
  have hy2 := psum_eq_count (split 0 w).2
  have hl2 := count_add_count (split 0 w).2
  obtain ⟨xs, rfl⟩ : ∃ xs, w = false :: xs := by
    cases w with
    | nil => simp at h
    | cons a xs => simp at h; subst h; exact ⟨xs, rfl⟩
  have hs0 : split 0 (false :: xs) = ((split 1 xs).1, false :: (split 1 xs).2) := by
    simp [split, stepOf]
  have hpre := snd_prefix k (false :: xs) hps hD'
  simp only [hs0] at g1 g2 hy1 hN' hl1 hsplit hsum hy2 hl2 hpre ⊢
  have hcnt' : (false :: xs).count true = n := hcnt
  have hps2 : psum (false :: (split 1 xs).2) = k := by
    rw [psum_cons] at hy2 ⊢; have := psum_cons false xs; simp only [psum_cons] at hsum
    have e : stepOf false = 1 := rfl
    omega
  have hgz := good_snd k _ hps2 hpre
  have hc2 : (false :: (split 1 xs).2).count true = n - k - U := by omega
  have hl2' : (false :: (split 1 xs).2).length = 2 * (n - k - U) + k := by omega
  refine ⟨(good_iff _ _).2 ⟨g1, g2⟩, ?_, ?_, hgz, ?_, ?_⟩
  · omega
  · omega
  · rw [List.length_map, (List.rotate_perm _ 1).length_eq]; exact hl2'
  · rw [count_map_not, (List.rotate_perm _ 1).count_eq]; exact hc2

end Split

open Split in
theorem split_bound (n k U : Nat) (hk : 1 ≤ k) :
    ((deals n).filter fun w => w.head? == some false && D w 0 == k && N w 0 == k + U).length ≤
      goodNum k U * goodNum k (n - k - U) := by
  classical
  let F : List Bool → List Bool × List Bool := fun w =>
    ((split 0 w).1, ((split 0 w).2.rotate 1).map not)
  let A := ((boolLists (2 * U + k)).filter fun y => good k y && y.count false == U).toFinset
  let B := ((boolLists (2 * (n - k - U) + k)).filter fun y =>
    good k y && y.count false == n - k - U).toFinset
  have hA : goodNum k U = A.card := by
    unfold goodNum
    exact (List.toFinset_card_of_nodup ((nodup_boolLists _).filter _)).symm
  have hB : goodNum k (n - k - U) = B.card := by
    unfold goodNum
    exact (List.toFinset_card_of_nodup ((nodup_boolLists _).filter _)).symm
  set S := ((deals n).filter fun w => w.head? == some false && D w 0 == k && N w 0 == k + U)
    with hS
  have hSn : S.Nodup := (nodup_deals n).filter _
  rw [← List.toFinset_card_of_nodup hSn, hA, hB, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn F
  · intro w hw
    simp only [Finset.mem_coe, List.mem_toFinset, hS, List.mem_filter, Bool.and_eq_true,
      beq_iff_eq] at hw
    obtain ⟨hwd, ⟨h1, h2⟩, h3⟩ := hw
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := core n k U w hwd h1 h2 h3
    simp only [Finset.mem_coe, Finset.mem_product, A, B, F, List.mem_toFinset, List.mem_filter,
      Bool.and_eq_true, beq_iff_eq, mem_boolLists]
    exact ⟨⟨c2, c1, c3⟩, c5, c4, c6⟩
  · intro w1 hw1 w2 hw2 heq
    simp only [F, Prod.mk.injEq] at heq
    obtain ⟨e1, e2⟩ := heq
    have e2' : (split 0 w1).2.rotate 1 = (split 0 w2).2.rotate 1 := by
      have := congrArg (List.map not) e2
      simpa [List.map_map, Function.comp_def] using this
    have e3 : (split 0 w1).2 = (split 0 w2).2 := by
      simpa using List.rotate_injective 1 e2'
    rw [← merge_split w1 0, ← merge_split w2 0, e1, e3]

end Whist.Limit
