import Whist.Limit.Rot
import Whist.Limit.Pairs

/-!
# L5: zero cases and exceptions (`proof/limit.md` §6)

**Z** and **Exc** lie in **NZ** (Lemma 2). Rotating to level `c ∈ (T_{j+1}, T_j]` (the tooth
`I_j`, of length `2D_j − 1`, `G(c) = j`), the rotation is in **NZ** iff `c` is among the `≤ 5`
levels of `I_j` within `2` of its ends. Teeth with `D_j ≤ K` are counted by `#{D_𝐇 ≤ K}`; on a
tooth with `D_j > K`, `(2K+1) L_c ≤ Σ_{I_j} L + (2K+1) TV_{I_j}(L)`, and
`|L_c − L_{c−1}| ≤ |vis_c| + |vis_{c−1}|`.
-/

namespace Whist.Limit
open Whist

variable {n : Nat} {d : List Bool}

theorem nearZero_of {k : Int} (h1 : pathMin d ≤ k) (h2 : k ≤ pathMax d)
    (h3 : -2 ≤ Tp n d k) (h4 : Tp n d k ≤ 2) : nearZero n d = true := by
  simp only [nearZero, List.any_eq_true, mem_intRange, decide_eq_true_eq]
  exact ⟨k, ⟨h1, h2⟩, h3, h4⟩

theorem zero_nz (hd : d ∈ deals n) (h : zeroCase n d = true) : nearZero n d = true := by
  obtain ⟨k, h1, h2, h3⟩ := zeroCase_iff.1 h
  exact nearZero_of h1 h2 (by omega) (by omega)

theorem exc_nz (hd : d ∈ deals n) (h : exc n d = true) : nearZero n d = true := by
  have hnz : zeroCase n d = false := by
    simp only [exc, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1
  obtain ⟨s1, s2, s3, s4⟩ := median_spec (n := n) hd
  rcases median_cases (n := n) hd with ⟨hz, -⟩ | ⟨-, hlt, -, -⟩
  · rw [hz] at hnz; exact absurd hnz (by simp)
  cases hE : eastAce n d
  · have := exc_west hd h hE
    exact nearZero_of s1 s2 (by omega) (by omega)
  · have := exc_east hd h hE
    exact nearZero_of (k := median n d + 1) (by omega) (by omega) (by omega) (by omega)

namespace NearZero

/-- Total variation controls differences. -/
theorem tv_aux (ℓ : ℤ → ℤ) (p : ℤ) : ∀ q : ℤ, p ≤ q →
    |ℓ q - ℓ p| ≤ ∑ e ∈ Finset.Ioc p q, |ℓ e - ℓ (e - 1)| := by
  intro q hq
  obtain ⟨t, rfl⟩ : ∃ t : Nat, q = p + t := ⟨(q - p).toNat, by omega⟩
  clear hq
  induction t with
  | zero => simp
  | succ t ih =>
    set q := p + (t : ℤ) with hqdef
    have hq : p ≤ q := by omega
    have hq1 : p + ((t + 1 : Nat) : ℤ) = q + 1 := by push_cast; omega
    rw [hq1]
    have : Finset.Ioc p (q + 1) = insert (q + 1) (Finset.Ioc p q) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp)]
    have h2 : ℓ (q + 1) - ℓ p = (ℓ (q + 1) - ℓ (q + 1 - 1)) + (ℓ q - ℓ p) := by
      simp
    rw [h2]
    calc _ ≤ |ℓ (q + 1) - ℓ (q + 1 - 1)| + |ℓ q - ℓ p| := abs_add_le _ _
      _ ≤ _ := by linarith

theorem tooth_bound (ℓ : ℤ → ℤ) (hℓ : ∀ e, 0 ≤ ℓ e) {a b s : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ b - a)
    {c : ℤ} (hc : c ∈ Finset.Ioc a b) :
    s * ℓ c ≤ ∑ e ∈ Finset.Ioc a b, ℓ e + s * ∑ e ∈ Finset.Ioc a b, |ℓ e - ℓ (e - 1)| := by
  set TV := ∑ e ∈ Finset.Ioc a b, |ℓ e - ℓ (e - 1)| with hTV
  have hTV0 : 0 ≤ TV := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum0 : 0 ≤ ∑ e ∈ Finset.Ioc a b, ℓ e := Finset.sum_nonneg fun e _ => hℓ e
  have key : ∀ c' ∈ Finset.Ioc a b, ℓ c - TV ≤ ℓ c' := by
    intro c' hc'
    simp only [Finset.mem_Ioc] at hc hc'
    have hsub : ∀ p q : ℤ, p ≤ q → a < p → q ≤ b →
        ∑ e ∈ Finset.Ioc p q, |ℓ e - ℓ (e - 1)| ≤ TV := by
      intro p q hpq hp hq
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx; simp only [Finset.mem_Ioc] at hx ⊢; omega
      · intros; exact abs_nonneg _
    rcases le_total c c' with h | h
    · have := tv_aux ℓ c c' h
      have := hsub c c' h (by omega) (by omega)
      have := neg_abs_le (ℓ c' - ℓ c)
      linarith
    · have := tv_aux ℓ c' c h
      have := hsub c' c h (by omega) (by omega)
      have := le_abs_self (ℓ c - ℓ c')
      linarith
  by_cases hx : ℓ c - TV ≤ 0
  · nlinarith
  · replace hx := not_le.1 hx
    have h1 : (b - a) * (ℓ c - TV) ≤ ∑ e ∈ Finset.Ioc a b, ℓ e := by
      have := Finset.card_nsmul_le_sum (Finset.Ioc a b) ℓ (ℓ c - TV) key
      rw [Int.card_Ioc, nsmul_eq_mul] at this
      rwa [Int.toNat_of_nonneg (by omega)] at this
    nlinarith


theorem D_eq_zero_of_max_le {k : Int} (hk : pathMax d ≤ k) : D d k = 0 := by
  unfold D; rw [List.count_eq_zero]
  intro hc; have := (downLevels_bounds hc).2; omega

open Classical in
/-- Levels `c` with `ρ_r ∈ NZ` and `D_{G(c)} > K`. -/
noncomputable def badSet (n K : Nat) (d : List Bool) : Finset ℤ :=
  (Finset.Icc (pathMin d) (pathMax d)).filter fun c =>
    (∃ j, pathMin d ≤ j ∧ j ≤ pathMax d ∧ |Tp n d j - c| ≤ 2) ∧ K < D d (G n d c)

/-- Teeth `j ∈ [m, M)` with `D_j > K`. -/
def teeth (K : Nat) (d : List Bool) : Finset ℤ :=
  (Finset.Ico (pathMin d) (pathMax d)).filter fun j => K < D d j

/-- The tooth `I_j = (T_{j+1}, T_j]`. -/
def tooth (n : Nat) (d : List Bool) (j : ℤ) : Finset ℤ := Finset.Ioc (Tp n d (j + 1)) (Tp n d j)

/-- The (at most five) levels of `I_j` within `2` of an end. -/
def fiveSet (n : Nat) (d : List Bool) (j : ℤ) : Finset ℤ :=
  ({Tp n d j, Tp n d j - 1, Tp n d j - 2, Tp n d (j + 1) + 1, Tp n d (j + 1) + 2} :
    Finset ℤ).filter fun c => c ∈ tooth n d j

theorem card_fiveSet_le (j : ℤ) : (fiveSet n d j).card ≤ 5 := by
  refine le_trans (Finset.card_filter_le _ _) ?_
  refine le_trans (Finset.card_insert_le _ _) ?_
  have h2 := Finset.card_insert_le (Tp n d j - 1)
    ({Tp n d j - 2, Tp n d (j + 1) + 1, Tp n d (j + 1) + 2} : Finset ℤ)
  have h3 := Finset.card_insert_le (Tp n d j - 2)
    ({Tp n d (j + 1) + 1, Tp n d (j + 1) + 2} : Finset ℤ)
  have h4 := Finset.card_insert_le (Tp n d (j + 1) + 1)
    ({Tp n d (j + 1) + 2} : Finset ℤ)
  simp only [Finset.card_singleton] at h4
  omega

theorem fiveSet_sub (j : ℤ) : fiveSet n d j ⊆ tooth n d j := fun c hc =>
  (Finset.mem_filter.1 hc).2

theorem badSet_sub (hd : d ∈ deals n) (K : Nat) :
    badSet n K d ⊆ (teeth K d).biUnion (fiveSet n d) := by
  intro c hc
  simp only [badSet, Finset.mem_filter, Finset.mem_Icc] at hc
  obtain ⟨⟨hc1, hc2⟩, ⟨j', hj1, hj2, hj3⟩, hK⟩ := hc
  obtain ⟨g1, g2, g3, g4⟩ := G_spec hd hc1 hc2
  set j := G n d c with hj
  have hjM : j < pathMax d := by
    by_contra h
    have := D_eq_zero_of_max_le (d := d) (k := j) (by omega)
    omega
  have hT1 : Tp n d (j + 1) < c := g4 (j + 1) (by omega) (by omega)
  rw [Finset.mem_biUnion]
  refine ⟨j, ?_, ?_⟩
  · simp only [teeth, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨g1, hjM⟩, hK⟩
  · simp only [fiveSet, tooth, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert,
      Finset.mem_singleton]
    obtain ⟨hl, hr⟩ := abs_le.1 hj3
    refine ⟨?_, hT1, g3⟩
    rcases le_or_gt j' j with h | h
    · have := Tp_anti hd hj1 h g2
      omega
    · have := Tp_anti hd (a := j + 1) (b := j') (by omega) (by omega) hj2
      omega


theorem tooth_len (j : ℤ) : Tp n d j - Tp n d (j + 1) = 2 * (D d j : ℤ) - 1 := by
  rw [Tp_succ]; ring

theorem tooth_disjoint (hd : d ∈ deals n) {j j' : ℤ} (h1 : pathMin d ≤ j) (h2 : j < pathMax d)
    (h1' : pathMin d ≤ j') (h2' : j' < pathMax d) (hne : j ≠ j') :
    Disjoint (tooth n d j) (tooth n d j') := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [tooth, Finset.mem_Ioc] at he he'
  rcases lt_or_gt_of_ne hne with h | h
  · have := Tp_anti hd (a := j + 1) (b := j') (by omega) (by omega) (by omega)
    omega
  · have := Tp_anti hd (a := j' + 1) (b := j) (by omega) (by omega) (by omega)
    omega

theorem tooth_sub (hd : d ∈ deals n) {j : ℤ} (h1 : pathMin d ≤ j) (h2 : j < pathMax d) :
    tooth n d j ⊆ Finset.Icc (-(n : ℤ)) n := by
  intro e he
  simp only [tooth, Finset.mem_Ioc, Finset.mem_Icc] at he ⊢
  have a1 := Tp_anti hd (a := pathMin d) (b := j) le_rfl h1 (by omega)
  have a2 := Tp_anti hd (a := j + 1) (b := pathMax d) (by omega) (by omega) le_rfl
  have b1 := Tp_of_le_min hd (k := pathMin d) le_rfl
  have b2 := Tp_of_max_le (n := n) (d := d) (k := pathMax d) le_rfl
  have := pathMin_nonpos d
  have := pathMax_nonneg d
  omega

/-- The core bound: bad levels, weighted by the local time. -/
theorem bad_bound (hd : d ∈ deals n) (K : Nat) :
    (2 * K + 1 : ℤ) * ∑ c ∈ badSet n K d, (L d c : ℤ) ≤
      5 * ∑ e ∈ Finset.Icc (-(n : ℤ)) n,
        ((L d e : ℤ) + (2 * K + 1) * |(L d e : ℤ) - L d (e - 1)|) := by
  set ℓ : ℤ → ℤ := fun c => (L d c : ℤ) with hℓ
  set s : ℤ := 2 * K + 1 with hs
  have hℓ0 : ∀ e, 0 ≤ ℓ e := fun e => by simp [hℓ]
  have hs0 : 0 ≤ s := by omega
  set w : ℤ → ℤ := fun e => ℓ e + s * |ℓ e - ℓ (e - 1)| with hw
  have hw0 : ∀ e, 0 ≤ w e := fun e => by
    have := hℓ0 e; have := abs_nonneg (ℓ e - ℓ (e - 1)); simp only [hw]; positivity
  show s * ∑ c ∈ badSet n K d, ℓ c ≤ 5 * ∑ e ∈ Finset.Icc (-(n : ℤ)) n, w e
  have hdisj : (teeth K d : Set ℤ).PairwiseDisjoint (fiveSet n d) := by
    intro j hj j' hj' hne
    simp only [teeth, Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hj hj'
    exact (tooth_disjoint hd hj.1.1 hj.1.2 hj'.1.1 hj'.1.2 hne).mono (fiveSet_sub _) (fiveSet_sub _)
  have hdisj' : (teeth K d : Set ℤ).PairwiseDisjoint (tooth n d) := by
    intro j hj j' hj' hne
    simp only [teeth, Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hj hj'
    exact tooth_disjoint hd hj.1.1 hj.1.2 hj'.1.1 hj'.1.2 hne
  -- per tooth
  have htooth : ∀ j ∈ teeth K d, ∑ c ∈ fiveSet n d j, s * ℓ c ≤ 5 * ∑ e ∈ tooth n d j, w e := by
    intro j hj
    simp only [teeth, Finset.mem_filter, Finset.mem_Ico] at hj
    have hlen := tooth_len (n := n) (d := d) j
    have hWsum : ∑ e ∈ tooth n d j, w e =
        ∑ e ∈ tooth n d j, ℓ e + s * ∑ e ∈ tooth n d j, |ℓ e - ℓ (e - 1)| := by
      simp only [hw, Finset.sum_add_distrib, Finset.mul_sum]
    have hW0 : 0 ≤ ∑ e ∈ tooth n d j, w e := Finset.sum_nonneg fun e _ => hw0 e
    calc ∑ c ∈ fiveSet n d j, s * ℓ c
        ≤ ∑ c ∈ fiveSet n d j, ∑ e ∈ tooth n d j, w e := by
          apply Finset.sum_le_sum
          intro c hc
          rw [hWsum]
          exact tooth_bound ℓ hℓ0 hs0 (by omega) (fiveSet_sub _ hc)
      _ = (fiveSet n d j).card * ∑ e ∈ tooth n d j, w e := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * ∑ e ∈ tooth n d j, w e := by
          have := card_fiveSet_le (n := n) (d := d) j
          have : ((fiveSet n d j).card : ℤ) ≤ 5 := by exact_mod_cast this
          nlinarith
  calc s * ∑ c ∈ badSet n K d, ℓ c = ∑ c ∈ badSet n K d, s * ℓ c := by rw [Finset.mul_sum]
    _ ≤ ∑ c ∈ (teeth K d).biUnion (fiveSet n d), s * ℓ c :=
        Finset.sum_le_sum_of_subset_of_nonneg (badSet_sub hd K)
          (fun e _ _ => mul_nonneg hs0 (hℓ0 e))
    _ = ∑ j ∈ teeth K d, ∑ c ∈ fiveSet n d j, s * ℓ c := Finset.sum_biUnion hdisj
    _ ≤ ∑ j ∈ teeth K d, 5 * ∑ e ∈ tooth n d j, w e := Finset.sum_le_sum htooth
    _ = 5 * ∑ e ∈ (teeth K d).biUnion (tooth n d), w e := by
        rw [← Finset.mul_sum, Finset.sum_biUnion hdisj']
    _ ≤ 5 * ∑ e ∈ Finset.Icc (-(n : ℤ)) n, w e := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hw0 e)
        intro e he
        obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.1 he
        simp only [teeth, Finset.mem_filter, Finset.mem_Ico] at hj
        exact tooth_sub hd hj.1.1 hj.1.2 hej


theorem L_card (d : List Bool) (c : Int) :
    L d c = (Finset.filter (fun r => lev d (r + 1) = c) (Finset.range d.length)).card := by
  simp [L, Finset.card, Finset.filter_val, Finset.range_val, Multiset.range]

theorem lev_bounds (hd : d ∈ deals n) (r : Nat) : -(n : Int) ≤ lev d r ∧ lev d r ≤ n :=
  ⟨le_trans (pathMin_ge hd) (pathMin_le_lev d r), le_trans (lev_le_pathMax d r) (pathMax_le hd)⟩

theorem sum_lev (hd : d ∈ deals n) (h : ℤ → ℕ) :
    ∑ r ∈ Finset.range (2 * n), h (lev d (r + 1)) =
      ∑ c ∈ Finset.Icc (-(n : ℤ)) n, L d c * h c := by
  have hl : d.length = 2 * n := (mem_deals.1 hd).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun r => lev d (r + 1)) (t := Finset.Icc (-(n : ℤ)) n)
    (fun r _ => by simp only [Finset.mem_Icc]; exact lev_bounds hd (r + 1))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.1 hr).2]), Finset.sum_const,
    L_card, hl, smul_eq_mul]

theorem sum_intRange (f : ℤ → ℤ) (lo hi : ℤ) :
    ((intRange lo hi).map f).sum = ∑ c ∈ Finset.Icc lo hi, f c := by
  have hnd : (intRange lo hi).Nodup := by
    unfold intRange
    exact (List.nodup_range).map (fun a b h => by simpa using h)
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext x; simp [mem_intRange]


theorem vis_zero (hd : d ∈ deals n) {c : Int} (h : c < pathMin d ∨ pathMax d < c) :
    vis d c = 0 := by
  have := natAbs_vis_le_L d c
  rw [L_eq_zero d h] at this
  omega

theorem visAbs_eq (n : Nat) (d : List Bool) :
    (visAbs n d : ℤ) = ∑ c ∈ Finset.Icc (-(n : ℤ)) n, |vis d c| := by
  rw [← sum_intRange (fun c => |vis d c|), visAbs]
  push_cast
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  simp [Int.natCast_natAbs]

theorem shift_le (hd : d ∈ deals n) :
    ∑ e ∈ Finset.Icc (-(n : ℤ)) n, |vis d (e - 1)| ≤ ∑ c ∈ Finset.Icc (-(n : ℤ)) n, |vis d c| := by
  have h1 : ∑ e ∈ Finset.Icc (-(n : ℤ)) n, |vis d (e - 1)| =
      ∑ c ∈ (Finset.Icc (-(n : ℤ)) n).image (fun e => e - 1), |vis d c| := by
    rw [Finset.sum_image]
    intro x _ y _ h; simpa using h
  rw [h1]
  have hmin := pathMin_ge hd
  have hnot : (-(n : ℤ) - 1) ∉ Finset.Icc (-(n : ℤ)) n := by simp
  calc ∑ c ∈ (Finset.Icc (-(n : ℤ)) n).image (fun e => e - 1), |vis d c|
      ≤ ∑ c ∈ insert (-(n : ℤ) - 1) (Finset.Icc (-(n : ℤ)) n), |vis d c| := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_insert] at hx ⊢
          obtain ⟨e, he, rfl⟩ := hx
          omega
        · intros; exact abs_nonneg _
    _ = ∑ c ∈ Finset.Icc (-(n : ℤ)) n, |vis d c| := by
        rw [Finset.sum_insert hnot, vis_zero hd (Or.inl (by omega))]; simp

theorem tv_total (hd : d ∈ deals n) :
    ∑ e ∈ Finset.Icc (-(n : ℤ)) n, |(L d e : ℤ) - L d (e - 1)| ≤ 2 * (visAbs n d : ℤ) := by
  have h1 : ∀ e ∈ Finset.Icc (-(n : ℤ)) n,
      |(L d e : ℤ) - L d (e - 1)| ≤ |vis d e| + |vis d (e - 1)| := by
    intro e _
    have a1 : (L d e : ℤ) = D d e + D d (e - 1) := by exact_mod_cast L_eq hd e
    have a2 : (L d (e - 1) : ℤ) = D d (e - 1) + D d (e - 1 - 1) := by
      exact_mod_cast L_eq hd (e - 1)
    have a3 := vis_eq hd e
    have a4 := vis_eq hd (e - 1)
    have := le_abs_self (vis d e); have := neg_abs_le (vis d e)
    have := le_abs_self (vis d (e - 1)); have := neg_abs_le (vis d (e - 1))
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ ∑ e ∈ Finset.Icc (-(n : ℤ)) n, (|vis d e| + |vis d (e - 1)|) := Finset.sum_le_sum h1
    _ = ∑ e ∈ Finset.Icc (-(n : ℤ)) n, |vis d e| + ∑ e ∈ Finset.Icc (-(n : ℤ)) n, |vis d (e - 1)| :=
        Finset.sum_add_distrib
    _ ≤ 2 * (visAbs n d : ℤ) := by
        rw [visAbs_eq]; have := shift_le hd; linarith

theorem sum_L_int (hd : d ∈ deals n) : ∑ e ∈ Finset.Icc (-(n : ℤ)) n, (L d e : ℤ) = 2 * n := by
  rw [← sum_intRange (fun e => (L d e : ℤ))]
  have := sum_L hd
  have h2 : (((intRange (-(n : ℤ)) n).map fun c => (L d c : ℤ)).sum) =
      (((intRange (-(n : ℤ)) n).map fun c => L d c).sum : ℕ) := by
    push_cast [List.map_map]; rfl
  rw [h2, this]; push_cast; ring


open Classical in
theorem pointwise (hd : d ∈ deals n) (K : Nat) {r : Nat} (hr : r < 2 * n) :
    (nearZero n (rot (r + 1) d)).toNat ≤
      (decide (D (rot (r + 1) d) (median n (rot (r + 1) d)) ≤ K)).toNat +
        (if lev d (r + 1) ∈ badSet n K d then 1 else 0) := by
  have hr' : r + 1 ≤ 2 * n := hr
  rw [Dmed_rot hd hr']
  by_cases h1 : nearZero n (rot (r + 1) d) = true
  · by_cases h2 : D d (G n d (lev d (r + 1))) ≤ K
    · simp [h1, h2]
    · have hbad : lev d (r + 1) ∈ badSet n K d := by
        simp only [badSet, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨pathMin_le_lev d _, lev_le_pathMax d _⟩, (nearZero_rot hd hr').1 h1, by omega⟩
      simp [h1, h2, hbad]
  · simp [h1]

theorem badSet_sub_Icc (hd : d ∈ deals n) (K : Nat) : badSet n K d ⊆ Finset.Icc (-(n : ℤ)) n := by
  intro c hc
  simp only [badSet, Finset.mem_filter, Finset.mem_Icc] at hc ⊢
  have := pathMin_ge hd; have := pathMax_le hd
  omega

open Classical in
theorem deal_bound (hd : d ∈ deals n) (K : Nat) :
    (2 * K + 1) * ∑ r ∈ Finset.range (2 * n), (nearZero n (rot (r + 1) d)).toNat ≤
      (2 * K + 1) * ∑ r ∈ Finset.range (2 * n),
        (decide (D (rot (r + 1) d) (median n (rot (r + 1) d)) ≤ K)).toNat +
      10 * n + 10 * (2 * K + 1) * visAbs n d := by
  have hsum : ∑ r ∈ Finset.range (2 * n), (nearZero n (rot (r + 1) d)).toNat ≤
      ∑ r ∈ Finset.range (2 * n),
        (decide (D (rot (r + 1) d) (median n (rot (r + 1) d)) ≤ K)).toNat +
      ∑ c ∈ badSet n K d, L d c := by
    calc _ ≤ ∑ r ∈ Finset.range (2 * n),
          ((decide (D (rot (r + 1) d) (median n (rot (r + 1) d)) ≤ K)).toNat +
            (if lev d (r + 1) ∈ badSet n K d then 1 else 0)) :=
          Finset.sum_le_sum fun r hr => pointwise hd K (Finset.mem_range.1 hr)
      _ = _ := by
          rw [Finset.sum_add_distrib, sum_lev hd (fun c => if c ∈ badSet n K d then 1 else 0)]
          congr 1
          simp only [mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (badSet_sub_Icc hd K)]
  have hb := bad_bound hd K
  have htv := tv_total hd
  have hL := sum_L_int hd
  have hexp : ∑ e ∈ Finset.Icc (-(n : ℤ)) n,
        ((L d e : ℤ) + (2 * K + 1) * |(L d e : ℤ) - L d (e - 1)|) =
      ∑ e ∈ Finset.Icc (-(n : ℤ)) n, (L d e : ℤ) +
        (2 * K + 1) * ∑ e ∈ Finset.Icc (-(n : ℤ)) n, |(L d e : ℤ) - L d (e - 1)| := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hexp, hL] at hb
  have hK : (0 : ℤ) ≤ 2 * K + 1 := by omega
  have h3 := mul_le_mul_of_nonneg_left htv hK
  have h4 : ((2 * K + 1 : ℕ) : ℤ) * (∑ r ∈ Finset.range (2 * n), (nearZero n (rot (r + 1) d)).toNat : ℕ) ≤
      ((2 * K + 1 : ℕ) : ℤ) * ((∑ r ∈ Finset.range (2 * n),
        (decide (D (rot (r + 1) d) (median n (rot (r + 1) d)) ≤ K)).toNat : ℕ) +
        (∑ c ∈ badSet n K d, L d c : ℕ)) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (by positivity)
  have : ((2 * K + 1) * ∑ r ∈ Finset.range (2 * n), (nearZero n (rot (r + 1) d)).toNat : ℕ) ≤
      ((2 * K + 1) * ∑ r ∈ Finset.range (2 * n),
        (decide (D (rot (r + 1) d) (median n (rot (r + 1) d)) ≤ K)).toNat +
      10 * n + 10 * (2 * K + 1) * visAbs n d : ℕ) := by
    push_cast at h4 ⊢
    nlinarith
  exact_mod_cast this


theorem filter_length_eq (l : List (List Bool)) (p : List Bool → Bool) :
    (l.filter p).length = (l.map fun d => (p d).toNat).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [List.filter_cons, h, ih] <;> omega

theorem sum_swap {α : Type} (l : List α) (s : Finset ℕ) (g : ℕ → α → ℕ) :
    (l.map fun a => ∑ r ∈ s, g r a).sum = ∑ r ∈ s, (l.map (g r)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

theorem sum_affine (l : List (List Bool)) (f g : List Bool → ℕ) (a c b : ℕ) :
    (l.map fun d => a * f d + c + b * g d).sum =
      a * (l.map f).sum + c * l.length + b * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

theorem sum_rot_count (n : Nat) (p : List Bool → Bool) :
    ((deals n).map fun d => ∑ r ∈ Finset.range (2 * n), (p (rot (r + 1) d)).toNat).sum =
      2 * n * dealCount n p := by
  rw [sum_swap]
  rw [Finset.sum_congr rfl (fun r _ => sum_rot n (r + 1) (fun d => (p d).toNat))]
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, dealCount, filter_length_eq]

end NearZero

/-- **L5:** `(2K+1) 2n #NZ ≤ (2K+1) 2n #{D_𝐇 ≤ K} + 10n C(2n,n) + 10(2K+1) Q`. -/
theorem nz_bound (n K : Nat) :
    2 * n * (2 * K + 1) * dealCount n (nearZero n) ≤
      2 * n * (2 * K + 1) * dealCount n (fun d => decide (D d (median n d) ≤ K)) +
        10 * n * (deals n).length + 10 * (2 * K + 1) * Q n := by
  open NearZero in
  have h1 := sum_rot_count n (nearZero n)
  have h2 := sum_rot_count n (fun d => decide (D d (median n d) ≤ K))
  have h3 : ((deals n).map fun d => (2 * K + 1) * ∑ r ∈ Finset.range (2 * n),
        (nearZero n (rot (r + 1) d)).toNat).sum ≤
      ((deals n).map fun d => (2 * K + 1) * (∑ r ∈ Finset.range (2 * n),
        (decide (D (rot (r + 1) d) (median n (rot (r + 1) d)) ≤ K)).toNat) +
        10 * n + 10 * (2 * K + 1) * visAbs n d).sum := by
    apply List.sum_le_sum
    intro d hd
    exact deal_bound hd K
  rw [sum_affine] at h3
  have h4 : ((deals n).map fun d => (2 * K + 1) * ∑ r ∈ Finset.range (2 * n),
        (nearZero n (rot (r + 1) d)).toNat).sum =
      (2 * K + 1) * (2 * n * dealCount n (nearZero n)) := by
    rw [← h1, ← List.sum_map_mul_left]
  beta_reduce at h2
  rw [h4, h2] at h3
  have hQ : Q n = ((deals n).map (visAbs n)).sum := rfl
  rw [hQ]
  linarith

end Whist.Limit

