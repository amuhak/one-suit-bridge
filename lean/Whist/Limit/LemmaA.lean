import Whist.Limit.Rot

/-!
# Lemma A, as an injection (`proof/L6.md` §1)

If `D_𝐇 = k ≥ 1` then `𝐇 < M` and `0 ≤ T_𝐇 ≤ 2k − 2`, so `|2N_𝐇 − n| ≤ |𝐇| + 2k − 2`. Rotate
the deal to start at its first up-step from level `𝐇`: the result `w` starts with an up-step,
has `D^w_0 = k` and `N^w_0 = N_𝐇`. The map `d ↦ (r, w)` is injective (`d` is `w` rotated back).
-/

namespace Whist.Limit
open Whist

namespace LemmaA

/-- A walk from `s ≤ k` visiting `≥ k + 1` has an up-step from level `k`. -/
theorem up1 {k : Int} : ∀ (xs : List Bool) (s : Int), s ≤ k →
    (∃ y ∈ levelsFrom s xs, k + 1 ≤ y) →
    ∃ r, r < xs.length ∧ (levelsFrom s xs).getD r 0 = k ∧ xs.getD r false = false
  | [], s, hs, ⟨y, hy, hyk⟩ => by simp [levelsFrom] at hy; omega
  | x :: xs, s, hs, ⟨y, hy, hyk⟩ => by
    rcases List.mem_cons.1 hy with rfl | hy
    · omega
    · cases x
      · by_cases e : s = k
        · exact ⟨0, by simp, by simp [levelsFrom, e], by simp⟩
        · obtain ⟨r, h1, h2, h3⟩ := up1 xs (s + stepOf false) (by simp [stepOf]; omega)
            ⟨y, hy, hyk⟩
          exact ⟨r + 1, by simpa using h1, by simpa [levelsFrom] using h2, by simpa using h3⟩
      · obtain ⟨r, h1, h2, h3⟩ := up1 xs (s + stepOf true) (by simp [stepOf]; omega)
          ⟨y, hy, hyk⟩
        exact ⟨r + 1, by simpa using h1, by simpa [levelsFrom] using h2, by simpa using h3⟩

/-- A walk visiting `≤ k` and ending at `≥ k + 1` has an up-step from level `k`. -/
theorem up2 {k : Int} : ∀ (xs : List Bool) (s : Int),
    (∃ y ∈ levelsFrom s xs, y ≤ k) → k + 1 ≤ s + xs.count false - xs.count true →
    ∃ r, r < xs.length ∧ (levelsFrom s xs).getD r 0 = k ∧ xs.getD r false = false
  | [], s, ⟨y, hy, hyk⟩, he => by simp [levelsFrom] at hy; simp at he; omega
  | x :: xs, s, ⟨y, hy, hyk⟩, he => by
    have he' : k + 1 ≤ (s + stepOf x) + xs.count false - xs.count true := by
      cases x <;> simp [stepOf] at he ⊢ <;> omega
    rcases List.mem_cons.1 hy with hys | hy
    · rw [hys] at hyk
      by_cases hs : s ≤ k
      · exact up1 (x :: xs) s hs ⟨_, end_mem_levelsFrom s (x :: xs), he⟩
      · omega
    · obtain ⟨r, h1, h2, h3⟩ := up2 xs (s + stepOf x) ⟨y, hy, hyk⟩ he'
      exact ⟨r + 1, by simpa using h1, by simpa [levelsFrom] using h2, by simpa using h3⟩

/-- Every level of a walk is the level after some prefix. -/
theorem exists_prefix : ∀ (xs : List Bool) (s y : Int), y ∈ levelsFrom s xs →
    ∃ p q, xs = p ++ q ∧ y = s + p.count false - p.count true
  | [], s, y, h => ⟨[], [], rfl, by simp [levelsFrom] at h; simp [h]⟩
  | x :: xs, s, y, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨[], x :: xs, rfl, by simp⟩
    · obtain ⟨p, q, hpq, hy⟩ := exists_prefix xs (s + stepOf x) y h
      refine ⟨x :: p, q, by simp [hpq], ?_⟩
      cases x <;> simp [stepOf] at hy ⊢ <;> omega

/-- If `D_𝐇 ≥ 1` there is an up-step from level `𝐇`. -/
theorem exists_up (hd : d ∈ deals n) (hD : 1 ≤ D d (median n d)) :
    ∃ r, r < 2 * n ∧ lev d r = median n d ∧ d.getD r false = false := by
  have hlen := (mem_deals.1 hd).1
  have hmem : median n d ∈ downLevels d := by
    unfold D at hD; exact List.count_pos_iff.1 hD
  have hlt : median n d + 1 ≤ pathMax d := (downLevels_bounds hmem).2
  have key : ∃ r, r < d.length ∧ (levelsFrom 0 d).getD r 0 = median n d ∧ d.getD r false = false := by
    by_cases h0 : 0 ≤ median n d
    · exact up1 d 0 h0 ⟨_, pathMax_mem d, hlt⟩
    · refine up2 d 0 ⟨median n d, (downFrom_mem_levels hmem).1, le_rfl⟩ ?_
      rw [count_false_of_mem_deals hd, (mem_deals.1 hd).2]; omega
  obtain ⟨r, h1, h2, h3⟩ := key
  exact ⟨r, by omega, h2, h3⟩

end LemmaA

theorem lemmaA (n k ρ : Nat) (hk : 1 ≤ k) :
    dealCount n (fun d => D d (median n d) == k && decide (|median n d| ≤ ρ)) ≤
      2 * n * ((deals n).filter fun w => w.head? == some false && D w 0 == k &&
        decide (|2 * (N w 0 : Int) - n| ≤ ρ + 2 * k - 2)).length := by
  classical
  unfold dealCount
  rw [← List.toFinset_card_of_nodup ((nodup_deals n).filter _),
    ← List.toFinset_card_of_nodup ((nodup_deals n).filter _)]
  rw [show ∀ m : Nat, ∀ t : Finset (List Bool), m * t.card = (Finset.range m ×ˢ t).card from
    fun m t => by simp [Finset.card_product]]
  let rr : List Bool → Nat := fun d =>
    if h : ∃ r, r < 2 * n ∧ lev d r = median n d ∧ d.getD r false = false
    then Classical.choose h else 0
  have hrr : ∀ d, d ∈ deals n → 1 ≤ D d (median n d) →
      rr d < 2 * n ∧ lev d (rr d) = median n d ∧ d.getD (rr d) false = false := by
    intro d hd hD
    have hex := LemmaA.exists_up hd hD
    simp only [rr, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  refine Finset.card_le_card_of_injOn (fun d => (rr d, rot (rr d) d)) ?_ ?_
  · intro d hd
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
    obtain ⟨hdd, hDk, hρ⟩ := hd
    obtain ⟨hr1, hr2, hr3⟩ := hrr d hdd (by omega)
    obtain ⟨s1, s2, s3, s4⟩ := median_spec (n := n) hdd
    have hmem : median n d ∈ downLevels d := by
      unfold D at hDk
      exact List.count_pos_iff.1 (by omega)
    have hlt : median n d + 1 ≤ pathMax d := (downLevels_bounds hmem).2
    have hT1 := s4 (median n d + 1) (by omega) hlt
    rw [Tp_succ, hDk] at hT1
    have hTp : Tp n d (median n d) = 2 * (N d (median n d) : Int) - n + median n d := rfl
    rw [abs_le] at hρ
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, List.mem_toFinset,
      List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨hr1, rot_mem_deals _ hdd, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · unfold rot
      rw [List.head?_rotate (by rw [(mem_deals.1 hdd).1]; exact hr1),
        List.getElem?_eq_getElem (by rw [(mem_deals.1 hdd).1]; exact hr1)]
      have : d.getD (rr d) false = d[rr d]'(by rw [(mem_deals.1 hdd).1]; exact hr1) := by
        simp [List.getElem?_eq_getElem (by rw [(mem_deals.1 hdd).1]; exact hr1)]
      rw [← this, hr3]
    · rw [D_rot hdd hr1.le, zero_add, hr2, hDk]
    · rw [N_rot hdd hr1.le, zero_add, hr2, abs_le]
      constructor <;> omega
  · intro a ha b hb h
    simp only [Finset.mem_coe] at ha hb
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact List.rotate_injective _ h2

/-- `D_𝐇 = 0` forces `𝐇 = M = n`: a single deal. -/
theorem Dmed_zero (n : Nat) : dealCount n (fun d => D d (median n d) == 0) ≤ 1 := by
  classical
  have key : ∀ d ∈ (deals n).filter (fun d => D d (median n d) == 0),
      d = List.replicate n false ++ List.replicate n true := by
    intro d hd
    rw [List.mem_filter] at hd
    obtain ⟨hdd, hD⟩ := hd
    have hD : D d (median n d) = 0 := by simpa using hD
    obtain ⟨s1, s2, s3, s4⟩ := median_spec (n := n) hdd
    have hMn := pathMax_le hdd
    have hH : median n d = pathMax d := by
      by_contra hne
      have := D_pos hdd s1 (lt_of_le_of_ne s2 hne)
      omega
    have hT : Tp n d (pathMax d) = pathMax d - n := Tp_of_max_le le_rfl
    rw [hH] at s3
    have hM : pathMax d = n := by omega
    obtain ⟨p, q, hpq, hy⟩ := LemmaA.exists_prefix d 0 _ (pathMax_mem d)
    have hcf := count_false_of_mem_deals hdd
    have hct := (mem_deals.1 hdd).2
    have hlen := (mem_deals.1 hdd).1
    have e1 : d.count false = p.count false + q.count false := by rw [hpq, List.count_append]
    have e2 : d.count true = p.count true + q.count true := by rw [hpq, List.count_append]
    have hp1 : p.count true = 0 := by omega
    have hp2 : p.count false = n := by omega
    have hq1 : q.count false = 0 := by omega
    have hq2 : q.count true = n := by omega
    have hpl := (count_true_add_count_false p)
    have hql := (count_true_add_count_false q)
    rw [hpq]
    congr 1
    · rw [List.eq_replicate_iff]
      refine ⟨by omega, fun b hb => ?_⟩
      cases b
      · rfl
      · have := List.count_pos_iff.2 hb; omega
    · rw [List.eq_replicate_iff]
      refine ⟨by omega, fun b hb => ?_⟩
      cases b
      · have := List.count_pos_iff.2 hb; omega
      · rfl
  unfold dealCount
  have hnd : ((deals n).filter (fun d => D d (median n d) == 0)).Nodup := (nodup_deals n).filter _
  have hsub : (deals n).filter (fun d => D d (median n d) == 0) ⊆
      [List.replicate n false ++ List.replicate n true] := fun d hd => by
    simp [key d hd]
  exact (hnd.subperm hsub).length_le

end Whist.Limit
