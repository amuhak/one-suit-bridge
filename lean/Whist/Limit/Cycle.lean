import Whist.Limit.Defs

/-!
# The cycle lemma bound `Cat_k(j) ≤ k/(2j+k) · C(2j+k, j)` (`proof/L6.md` A0)

Let `N = 2j + k`. A sequence `x` with `j` up-steps (sum `−k`) has at most `k` rotations that are
`k`-good: a good rotation starts at a time `s` that is a strict prefix minimum of `x`'s partial
sums `S`, with `S_s ∈ [μ, μ + k − 1]` (`μ = min_{t<N} S_t`), and `s ↦ S_s` is injective on those
times. Counting pairs `(x, s)` with `rotate s x` good: each good `y` arises from exactly `N` pairs.
-/

namespace Whist.Limit
open Whist

namespace Cycle


theorem mem_boolLists (m : Nat) (x : List Bool) : x ∈ boolLists m ↔ x.length = m := by
  induction m generalizing x with
  | zero => cases x <;> simp [boolLists]
  | succ m ih =>
    cases x with
    | nil => simp [boolLists]
    | cons b x => cases b <;> simp [boolLists, ih]

theorem nodup_boolLists (m : Nat) : (boolLists m).Nodup := by
  induction m with
  | zero => simp [boolLists]
  | succ m ih =>
    simp only [boolLists]
    rw [List.nodup_append]
    refine ⟨ih.map (fun a b h => by simpa using h), ih.map (fun a b h => by simpa using h), ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨a', _, rfl⟩ := ha
    obtain ⟨b', _, rfl⟩ := hb
    simp

theorem card_filter_count (m j : Nat) :
    ((boolLists m).filter fun x => x.count false == j).length = m.choose j := by
  induction m generalizing j with
  | zero => cases j <;> simp [boolLists]
  | succ m ih =>
    simp only [boolLists, List.filter_append, List.length_append, List.filter_map,
      List.length_map]
    cases j with
    | zero =>
      have h1 : ((boolLists m).filter ((fun x : List Bool => x.count false == 0) ∘ (false :: ·))) = [] := by
        rw [List.filter_eq_nil_iff]; intro a _; simp
      have h0 := ih 0
      simp only [Function.comp_def] at h1 ⊢
      simp at h1 ⊢
      simpa [h1] using h0
    | succ j =>
      have h0 := ih (j+1)
      have h1 := ih j
      rw [Nat.choose_succ_succ, ← h0, ← h1]
      simp only [Function.comp_def]
      simp
      omega

theorem count_add (x : List Bool) : x.count false + x.count true = x.length := by
  induction x with
  | nil => simp
  | cons b x ih => cases b <;> simp <;> omega

theorem psum_eq (x : List Bool) : psum x = (x.count false : Int) - x.count true := by
  induction x with
  | nil => simp [psum]
  | cons b x ih =>
    cases b <;> simp [psum, stepOf, ] at ih ⊢ <;> omega


theorem psum_append (a b : List Bool) : psum (a ++ b) = psum a + psum b := by
  simp [psum]

theorem good_prefix {k : Nat} {y : List Bool} (h : good k y = true) (t : Nat) (ht : t < y.length) :
    -(k : Int) < psum (y.take t) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact h.2 t ht

theorem good_rotate {k : Nat} {x : List Bool} {s : Nat} (hs : s ≤ x.length)
    (hx : psum x = -(k : Int)) (h : good k (x.rotate s) = true) :
    (∀ v, v < s → psum (x.take s) < psum (x.take v)) ∧
    (∀ u, s ≤ u → u < x.length → psum (x.take s) - k < psum (x.take u)) := by
  have hrot := List.rotate_eq_drop_append_take hs
  have hlen : (x.rotate s).length = x.length := List.length_rotate ..
  have hdrop : psum (x.drop s) = -(k : Int) - psum (x.take s) := by
    have := psum_append (x.take s) (x.drop s)
    rw [List.take_append_drop] at this
    omega
  constructor
  · intro v hv
    have h1 := good_prefix h (x.length - s + v) (by omega)
    rw [hrot, List.take_append, List.length_drop,
      show x.length - s + v - (x.length - s) = v by omega, List.take_take, psum_append,
      List.take_of_length_le (by simp), hdrop,
      min_eq_left (by omega)] at h1
    omega
  · intro u hsu hu
    have h1 := good_prefix h (u - s) (by omega)
    rw [hrot, List.take_append_of_le_length (by simp; omega)] at h1
    have h2 := psum_append (x.take s) (List.take (u - s) (x.drop s))
    rw [← List.take_add, show s + (u - s) = u by omega] at h2
    omega

theorem card_good_rotations {k : Nat} (hk : 1 ≤ k) {x : List Bool} (hx : psum x = -(k : Int)) :
    ((Finset.range x.length).filter fun s => good k (x.rotate s) = true).card ≤ k := by
  have hne : 0 < x.length := by
    rcases Nat.eq_zero_or_pos x.length with h | h
    · rw [List.length_eq_zero_iff.mp h] at hx; simp [psum] at hx; omega
    · exact h
  obtain ⟨u, hu, humin⟩ := Finset.exists_min_image (Finset.range x.length)
    (fun t => psum (x.take t)) ⟨0, by simp [hne]⟩
  have key := Finset.card_le_card_of_injOn (s := (Finset.range x.length).filter
      fun s => good k (x.rotate s) = true)
    (t := Finset.Icc (psum (x.take u)) (psum (x.take u) + k - 1))
    (fun s => psum (x.take s)) ?_ ?_
  · rw [Int.card_Icc] at key
    omega
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs
    obtain ⟨hs1, hs2⟩ := hs
    obtain ⟨ha, hb⟩ := good_rotate hs1.le hx hs2
    simp only [Finset.coe_Icc, Set.mem_Icc]
    refine ⟨humin s (by simpa using hs1), ?_⟩
    rcases Nat.lt_or_ge u s with h | h
    · have := ha u h
      have := humin s (by simpa using hs1)
      omega
    · have := hb u h (by simpa using hu)
      omega
  · intro s hs s' hs' hss
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs hs'
    simp only at hss
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · have := (good_rotate hs'.1.le hx hs'.2).1 s h
      omega
    · have := (good_rotate hs.1.le hx hs.2).1 s' h
      omega

/-- Lists of length `N` with `j` `false`s. -/
def X (N j : Nat) : Finset (List Bool) :=
  (boolLists N).toFinset.filter fun x => x.count false = j

theorem mem_X {N j : Nat} {x : List Bool} : x ∈ X N j ↔ x.length = N ∧ x.count false = j := by
  simp [X, mem_boolLists]

theorem card_X (N j : Nat) : (X N j).card = N.choose j := by
  have : X N j = ((boolLists N).filter fun x => x.count false == j).toFinset := by
    ext x; simp [X]
  rw [this, List.toFinset_card_of_nodup ((nodup_boolLists N).filter _), card_filter_count]

theorem goodNum_eq (k j : Nat) :
    goodNum k j = ((X (2 * j + k) j).filter fun y => good k y = true).card := by
  have : (X (2 * j + k) j).filter (fun y => good k y = true) =
      ((boolLists (2 * j + k)).filter fun y => good k y && y.count false == j).toFinset := by
    ext x; simp [X]; tauto
  rw [this, List.toFinset_card_of_nodup ((nodup_boolLists _).filter _)]
  rfl

theorem rotate_mem_X {N j : Nat} {x : List Bool} (hx : x ∈ X N j) (s : Nat) :
    x.rotate s ∈ X N j := by
  rw [mem_X] at hx ⊢
  exact ⟨by rw [List.length_rotate]; exact hx.1, by rw [(List.rotate_perm x s).count_eq]; exact hx.2⟩

theorem rotate_rotate_back {x : List Bool} {a b : Nat} (hab : a + b = x.length) :
    (x.rotate a).rotate b = x := by
  rw [List.rotate_rotate, hab, List.rotate_length]

theorem psum_of_mem_X {k j : Nat} {x : List Bool} (hx : x ∈ X (2 * j + k) j) :
    psum x = -(k : Int) := by
  rw [mem_X] at hx
  have := count_add x
  rw [psum_eq]
  omega

theorem card_rot_good (k j s : Nat) (hs : s ≤ 2 * j + k) :
    ((X (2 * j + k) j).filter fun x => good k (x.rotate s) = true).card =
      ((X (2 * j + k) j).filter fun y => good k y = true).card := by
  refine Finset.card_nbij' (fun x => x.rotate s) (fun y => y.rotate (2 * j + k - s)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨rotate_mem_X hx.1 s, hx.2⟩
  · intro y hy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy ⊢
    have hy1 := (mem_X.mp hy.1).1
    refine ⟨rotate_mem_X hy.1 _, ?_⟩
    rw [rotate_rotate_back (by omega)]
    exact hy.2
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
    exact rotate_rotate_back (by rw [(mem_X.mp hx.1).1]; omega)
  · intro y hy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy
    exact rotate_rotate_back (by rw [(mem_X.mp hy.1).1]; omega)

end Cycle

theorem cycle_bound (k j : Nat) (hk : 1 ≤ k) :
    (2 * j + k) * goodNum k j ≤ k * (2 * j + k).choose j := by
  have h1 : ∑ x ∈ Cycle.X (2 * j + k) j,
      ((Finset.range (2 * j + k)).filter fun s => good k (x.rotate s) = true).card ≤
      ∑ _x ∈ Cycle.X (2 * j + k) j, k := by
    apply Finset.sum_le_sum
    intro x hx
    have hl := (Cycle.mem_X.mp hx).1
    have := Cycle.card_good_rotations hk (Cycle.psum_of_mem_X hx)
    rwa [hl] at this
  have h2 : ∑ x ∈ Cycle.X (2 * j + k) j,
      ((Finset.range (2 * j + k)).filter fun s => good k (x.rotate s) = true).card =
      (2 * j + k) * goodNum k j := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun _ => goodNum k j)]
    · simp
    · intro s hs
      rw [← Finset.card_filter, Cycle.card_rot_good k j s (by have := Finset.mem_range.mp hs; omega),
        Cycle.goodNum_eq]
  rw [← h2]
  simpa [Cycle.card_X, mul_comm] using h1

end Whist.Limit
