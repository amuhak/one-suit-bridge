import Whist.W91.Defs

/-!
# Basic facts about `A`, `T`, `H̲`, `H̄` on deals (Lemma 5.2 and consequences)
-/

namespace Whist
namespace W91

variable {n : Nat} {d : List Bool}

/-- Everything needed about `(H̲, H̄)`, in terms of the median `m` and `Tp`. -/
private theorem shape (hd : d ∈ deals n) :
    Hlo n d = median n d ∧ pathMin d ≤ median n d ∧ median n d ≤ pathMax d ∧
    0 ≤ Tp n d (median n d) ∧ (∀ k, median n d < k → k ≤ pathMax d → Tp n d k < 0) ∧
    ((Hhi n d = median n d ∧ Tp n d (median n d) = 0) ∨
      (Hhi n d = median n d + 1 ∧ -(n : Int) < pathMin d ∧ pathMax d < n ∧
        median n d < pathMax d ∧ 0 < Tp n d (median n d) ∧ Tp n d (median n d + 1) < 0)) := by
  obtain ⟨s1, s2, s3, s4⟩ := median_spec (n := n) hd
  refine ⟨Hlo_eq_median hd, s1, s2, s3, s4, ?_⟩
  rcases Hbars_cases hd with ⟨-, h, h2⟩ | ⟨-, h, h2, h3, h4, h5, h6⟩
  · left; exact ⟨by simp [Hhi, h], h2⟩
  · right; exact ⟨by simp [Hhi, h], h2, h3, h4, h5, h6⟩

theorem A_pm (hd : d ∈ deals n) {i j : Int} (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hj1 : 1 ≤ j)
    (hj2 : j ≤ n) : A n d i j = 1 ∨ A n d i j = -1 := by
  have := wCard_ne_eCard hd hi1 hi2 hj1 hj2
  unfold A
  rw [ite_eq_left ⟨hi1, hi2, hj1, hj2⟩]
  split_ifs <;> simp

theorem A_out {i j : Int} (h : ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n)) : A n d i j = 0 := by
  unfold A; rw [ite_eq_right h]

/-- The matrix is a staircase: a `+1` entry stays `+1` moving down (larger `i`) or left
(smaller `j`). -/
theorem A_mono (hd : d ∈ deals n) {i j i' j' : Int} (hi1 : 1 ≤ i) (hii : i ≤ i') (hi' : i' ≤ n)
    (hj' : 1 ≤ j') (hjj : j' ≤ j) (hj : j ≤ n) (h : A n d i j = 1) : A n d i' j' = 1 := by
  have hlt : eCard d j < wCard d i := by
    unfold A at h
    rw [ite_eq_left ⟨hi1, by omega, by omega, hj⟩] at h
    by_contra hc
    rw [ite_eq_right hc] at h; omega
  have h1 := wCard_le hd hi1 hii hi'
  have h2 := eCard_le hd hj' hjj hj
  exact A_eq_one (by omega) hi' hj' (by omega) (by omega)

theorem Hbars_bounds (hd : d ∈ deals n) :
    -(n : Int) ≤ Hlo n d ∧ Hlo n d ≤ n ∧ -(n : Int) ≤ Hhi n d ∧ Hhi n d ≤ n := by
  obtain ⟨e1, s1, s2, -, -, h⟩ := shape hd
  have := pathMin_ge hd
  have := pathMax_le hd
  rcases h with ⟨h, -⟩ | ⟨h, -, -, h3, -⟩ <;> omega

theorem Hlo_le_Hhi (hd : d ∈ deals n) : Hlo n d ≤ Hhi n d ∧ Hhi n d ≤ Hlo n d + 1 := by
  obtain ⟨e1, -, -, -, -, h⟩ := shape hd
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

theorem le_Hlo_of_T_nonneg (hd : d ∈ deals n) {k : Int} (h1 : -(n : Int) < k) (h2 : k < n)
    (hT : 0 ≤ T n d k) : k ≤ Hlo n d := by
  obtain ⟨e1, s1, s2, s3, s4, -⟩ := shape hd
  rw [T_eq_Tp hd (by omega) (by omega)] at hT
  rw [e1]
  by_contra hlt
  by_cases hk : k ≤ pathMax d
  · have := s4 k (by omega) hk; omega
  · have := Tp_of_max_le (n := n) (d := d) (k := k) (by omega); omega

theorem Hhi_le_of_T_nonpos (hd : d ∈ deals n) {k : Int} (h1 : -(n : Int) < k) (h2 : k < n)
    (hT : T n d k ≤ 0) : Hhi n d ≤ k := by
  obtain ⟨e1, s1, s2, s3, s4, h⟩ := shape hd
  rw [T_eq_Tp hd (by omega) (by omega)] at hT
  by_contra hlt
  have hkm : k ≤ median n d := by rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hpos : 0 < Tp n d k ∨ (k = median n d ∧ Tp n d k = 0) := by
    by_cases hk : pathMin d ≤ k
    · rcases eq_or_lt_of_le hkm with he | hlt'
      · rcases h with ⟨h, h'⟩ | ⟨h, -, -, -, h', -⟩
        · right; rw [he]; exact ⟨rfl, h'⟩
        · left; rw [he]; exact h'
      · have := Tp_strictAnti hd hk hlt' s2
        left; omega
    · have := Tp_of_le_min (n := n) hd (k := k) (by omega); left; omega
  rcases h with ⟨h, -⟩ | ⟨h, -, -, -, q, -⟩
  · rcases hpos with hp | ⟨hk, -⟩ <;> omega
  · rcases hpos with hp | ⟨hk, hz⟩
    · omega
    · rw [hk] at hz; omega

theorem T_pos_of_lt_Hlo (hd : d ∈ deals n) {k : Int} (h1 : -(n : Int) < k) (h2 : k < Hlo n d) :
    0 < T n d k := by
  obtain ⟨e1, s1, s2, s3, s4, -⟩ := shape hd
  have := pathMax_le hd
  rw [T_eq_Tp hd (by omega) (by omega)]
  by_cases hk : pathMin d ≤ k
  · have := Tp_strictAnti hd hk (show k < median n d by omega) s2; omega
  · have := Tp_of_le_min (n := n) hd (k := k) (by omega); omega

theorem T_neg_of_Hhi_lt (hd : d ∈ deals n) {k : Int} (h1 : Hhi n d < k) (h2 : k < n) :
    T n d k < 0 := by
  obtain ⟨e1, s1, s2, s3, s4, h⟩ := shape hd
  have hkm : median n d < k := by rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have := pathMin_ge hd
  rw [T_eq_Tp hd (by omega) (by omega)]
  by_cases hk : k ≤ pathMax d
  · exact s4 k hkm hk
  · have := Tp_of_max_le (n := n) (d := d) (k := k) (by omega); omega

theorem T_Hlo_nonneg (hd : d ∈ deals n) (h1 : -(n : Int) < Hlo n d) (h2 : Hlo n d < n) :
    0 ≤ T n d (Hlo n d) := by
  obtain ⟨e1, s1, s2, s3, s4, -⟩ := shape hd
  rw [T_eq_Tp hd (by omega) (by omega), e1]; exact s3

theorem T_Hhi_nonpos (hd : d ∈ deals n) (h1 : -(n : Int) < Hhi n d) (h2 : Hhi n d < n) :
    T n d (Hhi n d) ≤ 0 := by
  obtain ⟨e1, s1, s2, s3, s4, h⟩ := shape hd
  rw [T_eq_Tp hd (by omega) (by omega)]
  rcases h with ⟨h, h'⟩ | ⟨h, -, -, -, -, h'⟩
  · rw [h]; omega
  · rw [h]; omega

theorem Hbars_split (hd : d ∈ deals n) (h : Hlo n d ≠ Hhi n d) :
    Hhi n d = Hlo n d + 1 ∧ -(n : Int) < Hlo n d ∧ Hhi n d < n ∧
      0 < T n d (Hlo n d) ∧ T n d (Hhi n d) < 0 := by
  obtain ⟨e1, s1, s2, s3, s4, h'⟩ := shape hd
  rcases h' with ⟨h', -⟩ | ⟨h', p1, p2, p3, p4, p5⟩
  · omega
  · have hh : Hhi n d = Hlo n d + 1 := by omega
    have hb1 : -(n : Int) < Hlo n d := by omega
    have hb2 : Hhi n d < n := by omega
    refine ⟨hh, hb1, hb2, ?_, ?_⟩
    · rw [T_eq_Tp hd (by omega) (by omega), e1]; exact p4
    · rw [T_eq_Tp hd (by omega) (by omega), h']; exact p5

theorem T_Hlo_eq_zero (hd : d ∈ deals n) (h : Hlo n d = Hhi n d) (h1 : -(n : Int) < Hlo n d)
    (h2 : Hlo n d < n) : T n d (Hlo n d) = 0 := by
  obtain ⟨e1, s1, s2, s3, s4, h'⟩ := shape hd
  rcases h' with ⟨h', p⟩ | ⟨h', -⟩
  · rw [T_eq_Tp hd (by omega) (by omega), e1]; exact p
  · omega

theorem T_parity (hd : d ∈ deals n) {k : Int} (h1 : -(n : Int) ≤ k) (h2 : k ≤ n) :
    (T n d k - n - k) % 2 = 0 := by
  have := T_modEq hd h1 h2
  unfold Int.ModEq at this
  omega

theorem Hlo_eq_n_iff (hd : d ∈ deals n) (hn : 1 ≤ n) : Hlo n d = n ↔ A n d 1 n = 1 := by
  obtain ⟨e1, s1, s2, s3, s4, h⟩ := shape hd
  have hM := pathMax_le hd
  have hm0 := pathMin_nonpos d
  have hm := pathMin_ge hd
  have hTT : A n d 1 n = Tp n d (n - 1) := by
    rw [← T_top hn, T_eq_Tp hd (by omega) (by omega)]
  have hpm := A_pm hd (i := 1) (j := n) le_rfl (by omega) (by omega) le_rfl
  rw [hTT] at hpm ⊢
  constructor
  · intro hH
    have := Tp_succ_lt (n := n) hd (k := n - 1) (by omega) (by omega)
    rw [show (n : Int) - 1 + 1 = n by ring,
      Tp_of_max_le (n := n) (d := d) (k := n) (by omega)] at this
    omega
  · intro hA
    have hle := le_Hlo_of_T_nonneg hd (k := n - 1) (by omega) (by omega)
      (by rw [T_eq_Tp hd (by omega) (by omega)]; omega)
    rcases h with ⟨h, p⟩ | ⟨h, p1, p2, p3, p4, p5⟩
    · by_contra hne
      have hm1 : median n d = n - 1 := by omega
      rw [hm1] at p; omega
    · omega

theorem Hhi_eq_neg_n_iff (hd : d ∈ deals n) (hn : 1 ≤ n) : Hhi n d = -n ↔ A n d n 1 = -1 := by
  obtain ⟨e1, s1, s2, s3, s4, h⟩ := shape hd
  have hM := pathMax_le hd
  have hM0 := pathMax_nonneg d
  have hm0 := pathMin_nonpos d
  have hm := pathMin_ge hd
  have hTT : A n d n 1 = Tp n d (1 - n) := by
    rw [← T_bot hn, T_eq_Tp hd (by omega) (by omega)]
  have hpm := A_pm hd (i := n) (j := 1) (by omega) le_rfl le_rfl (by omega)
  rw [hTT] at hpm ⊢
  constructor
  · intro hH
    have hmn : pathMin d = -n := by
      rcases h with ⟨h, p⟩ | ⟨h, p1, p2, p3, p4, p5⟩ <;> omega
    have := Tp_succ_lt (n := n) hd (k := -n) (by omega) (by omega)
    rw [show -(n : Int) + 1 = 1 - n by ring, ← hmn,
      Tp_of_le_min hd (k := pathMin d) le_rfl] at this
    omega
  · intro hA
    have hpmin : pathMin d < 1 - n := by
      by_contra hc
      have := Tp_of_le_min (n := n) hd (k := 1 - n) (by omega); omega
    have hmn : pathMin d = -n := by omega
    have hmle : median n d ≤ -(n : Int) := by
      by_contra hc
      by_cases hk : 1 - (n : Int) ≤ pathMax d
      · have := Tp_anti hd (a := 1 - n) (b := median n d) (by omega) (by omega) s2
        omega
      · omega
    rcases h with ⟨h, p⟩ | ⟨h, p1, p2, p3, p4, p5⟩ <;> omega

theorem eastAce_iff (hd : d ∈ deals n) (hn : 1 ≤ n) : eastAce n d = true ↔ A n d n n = -1 := by
  have hne := wCard_ne_eCard hd (i := n) (j := n) (by omega) le_rfl (by omega) le_rfl
  unfold eastAce A
  rw [ite_eq_left ⟨by omega, le_rfl, by omega, le_rfl⟩]
  simp only [decide_eq_true_eq]
  split_ifs with h1
  · simp; omega
  · simp; omega

end W91
end Whist
