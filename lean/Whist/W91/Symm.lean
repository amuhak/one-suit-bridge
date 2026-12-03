import Whist.W91.Lib

/-!
# Swapping the hands: `A ↦ −Aᵀ`, `H ↦ −H`
-/

namespace Whist
namespace W91

variable {n : Nat} {d : List Bool}

private theorem wCard_map_not (d : List Bool) (i : Int) : wCard (d.map not) i = eCard d i := by
  unfold wCard eCard; rw [leaderHand_map_not]

private theorem eCard_map_not (d : List Bool) (i : Int) : eCard (d.map not) i = wCard d i := by
  unfold wCard eCard; rw [followerHand_map_not]

theorem A_map_not (hd : d ∈ deals n) (i j : Int) : A n (d.map not) i j = -A n d j i := by
  unfold A
  rw [wCard_map_not, eCard_map_not]
  by_cases h : 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n
  · have h' : 1 ≤ j ∧ j ≤ n ∧ 1 ≤ i ∧ i ≤ n := ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
    rw [ite_eq_left h, ite_eq_left h']
    have hne := wCard_ne_eCard hd h'.1 h'.2.1 h'.2.2.1 h'.2.2.2
    by_cases hlt : wCard d j < eCard d i
    · have : ¬ eCard d i < wCard d j := by omega
      simp [hlt, this]
    · have : eCard d i < wCard d j := by omega
      simp [hlt, this]
  · have h' : ¬ (1 ≤ j ∧ j ≤ n ∧ 1 ≤ i ∧ i ≤ n) := fun hh => h ⟨hh.2.2.1, hh.2.2.2, hh.1, hh.2.1⟩
    rw [ite_eq_right h, ite_eq_right h']; rfl
/-! ## Sums -/

private theorem isum_neg (lo hi : Int) (f : Int → Int) :
    isum lo hi (fun i => -f i) = -isum lo hi f := by
  unfold isum
  generalize (hi + 1 - lo).toNat = c
  induction c generalizing lo with
  | zero => rfl
  | succ c ih => simp only [sumFrom, ih]; ring

private theorem isum_congr {lo hi : Int} {f g : Int → Int} (h : ∀ i, f i = g i) :
    isum lo hi f = isum lo hi g := by
  rw [show f = g from funext h]

/-- A sum may be enlarged by zero terms. -/
private theorem isum_ext {a b a' b' : Int} {g : Int → Int} (h1 : a ≤ a') (h2 : a' ≤ b' + 1)
    (h3 : b' ≤ b) (hz : ∀ i, (i < a' ∨ b' < i) → g i = 0) : isum a b g = isum a' b' g := by
  have h : (b + 1 - a).toNat = (a' - a).toNat + ((b' + 1 - a').toNat + (b - b').toNat) := by omega
  have e1 : a + ((a' - a).toNat : Int) = a' := by omega
  have e2 : a' + ((b' + 1 - a').toNat : Int) = b' + 1 := by omega
  have hA : sumFrom g a (a' - a).toNat = 0 :=
    sumFrom_eq_zero fun i hi1 hi2 => hz i (Or.inl (by omega))
  have hC : sumFrom g (b' + 1) (b - b').toNat = 0 :=
    sumFrom_eq_zero fun i hi1 hi2 => hz i (Or.inr (by omega))
  unfold isum
  rw [h, sumFrom_add, sumFrom_add, hA, e1, e2, hC]
  simp

private theorem T_map_not (hd : d ∈ deals n) (k : Int) :
    T n (d.map not) k = -T n d (-k) := by
  unfold T
  have e1 : (isum 1 n fun i => A n (d.map not) i (i + k)) =
      -isum 1 n (fun i => A n d (i + k) i) := by
    rw [← isum_neg]; exact isum_congr fun i => A_map_not hd _ _
  rw [e1, neg_inj]
  set g : Int → Int := fun m => A n d m (m + -k) with hg
  have e2 : (isum 1 n fun i => A n d (i + k) i) = isum (1 + k) (n + k) g := by
    unfold isum
    rw [show ((n : Int) + k + 1 - (1 + k)).toNat = ((n : Int) + 1 - 1).toNat by omega,
      sumFrom_shift]
    refine congrArg (fun f => sumFrom f 1 _) (funext fun i => ?_)
    simp only [hg]; congr 1; ring
  rw [e2]
  have z1 : ∀ i, (i < 1 ∨ (n : Int) < i) → g i = 0 := fun i hi => A_out (by omega)
  have z2 : ∀ i, (i < 1 + k ∨ (n : Int) + k < i) → g i = 0 := fun i hi => A_out (by omega)
  rw [← isum_ext (a := min 1 (1 + k)) (b := max n (n + k)) (a' := 1 + k) (b' := n + k)
      (by omega) (by omega) (by omega) z2,
    isum_ext (a := min 1 (1 + k)) (b := max n (n + k)) (a' := 1) (b' := n) (by omega)
      (by omega) (by omega) z1]

/-! ## `(H̲, H̄)` -/

private theorem Hbars_swap_aux (hd : d ∈ deals n) :
    -Hhi n d ≤ Hlo n (d.map not) ∧ Hhi n (d.map not) ≤ -Hlo n d := by
  have hd' := map_not_mem_deals hd
  have hb := Hbars_bounds hd
  have hb' := Hbars_bounds hd'
  have hle := Hlo_le_Hhi hd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hb hb'; omega
  have hn' : 1 ≤ n := hn
  have a1 := A_map_not hd 1 n
  have a2 := A_map_not hd n 1
  have x1 := Hhi_eq_neg_n_iff hd hn'
  have x2 := Hlo_eq_n_iff hd hn'
  have y1 := Hlo_eq_n_iff hd' hn'
  have y2 := Hhi_eq_neg_n_iff hd' hn'
  have p1 := A_pm hd (i := n) (j := 1) (by omega) le_rfl le_rfl (by omega)
  have p2 := A_pm hd (i := 1) (j := n) le_rfl (by omega) (by omega) le_rfl
  constructor
  · by_cases h1 : Hhi n d = -n
    · have : Hlo n (d.map not) = n := y1.2 (by have := x1.1 h1; omega)
      omega
    · by_cases h2 : Hhi n d = n
      · omega
      · have hT := T_Hhi_nonpos hd (by omega) (by omega)
        have := le_Hlo_of_T_nonneg hd' (k := -Hhi n d) (by omega) (by omega)
          (by rw [T_map_not hd, neg_neg]; omega)
        exact this
  · by_cases h1 : Hlo n d = n
    · have : Hhi n (d.map not) = -n := y2.2 (by have := x2.1 h1; omega)
      omega
    · by_cases h2 : Hlo n d = -n
      · omega
      · have hT := T_Hlo_nonneg hd (by omega) (by omega)
        exact Hhi_le_of_T_nonpos hd' (k := -Hlo n d) (by omega) (by omega)
          (by rw [T_map_not hd, neg_neg]; omega)

private theorem map_not_map_not (d : List Bool) : (d.map not).map not = d := by
  simp [List.map_map, Function.comp_def]

private theorem Hlo_map_not (hd : d ∈ deals n) : Hlo n (d.map not) = -Hhi n d := by
  have h1 := Hbars_swap_aux hd
  have h2 := Hbars_swap_aux (map_not_mem_deals hd)
  rw [map_not_map_not] at h2
  omega

private theorem Hhi_map_not (hd : d ∈ deals n) : Hhi n (d.map not) = -Hlo n d := by
  have h1 := Hbars_swap_aux hd
  have h2 := Hbars_swap_aux (map_not_mem_deals hd)
  rw [map_not_map_not] at h2
  omega

private theorem isum_swap (hd : d ∈ deals n) (lo hi : Int) (p q : Int → Int) :
    isum lo hi (fun i => A n (d.map not) (p i) (q i)) = -isum lo hi (fun i => A n d (q i) (p i)) := by
  rw [← isum_neg]; exact isum_congr fun i => A_map_not hd _ _

private theorem E1s (hd : d ∈ deals n) : condE1 n (d.map not) = true ↔ condW1 n d = true := by
  simp only [condE1, condW1, decide_eq_true_eq, Hhi_map_not hd]; omega

private theorem W1s (hd : d ∈ deals n) : condW1 n (d.map not) = true ↔ condE1 n d = true := by
  simp only [condE1, condW1, decide_eq_true_eq, Hlo_map_not hd]; omega

private theorem E2s (hd : d ∈ deals n) : condE2 n (d.map not) = true ↔ condW2 n d = true := by
  simp only [condE2, condW2, decide_eq_true_eq, Hhi_map_not hd]
  rw [isum_swap hd]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  omega

private theorem W2s (hd : d ∈ deals n) : condW2 n (d.map not) = true ↔ condE2 n d = true := by
  simp only [condE2, condW2, decide_eq_true_eq, Hlo_map_not hd]
  rw [isum_swap hd]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  omega

private theorem E3s (hd : d ∈ deals n) (h1 : condW1 n d = true) :
    condE3 n (d.map not) = true ↔ condW3 n d = true := by
  rw [condE3_iff ((E1s hd).2 h1), condW3_iff h1]
  simp only [Hlo_map_not hd, Hhi_map_not hd]
  refine exists_congr fun k => ?_
  rw [isum_swap hd, isum_swap hd]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  omega

private theorem W3s (hd : d ∈ deals n) (h1 : condE1 n d = true) :
    condW3 n (d.map not) = true ↔ condE3 n d = true := by
  rw [condW3_iff ((W1s hd).2 h1), condE3_iff h1]
  simp only [Hlo_map_not hd, Hhi_map_not hd]
  refine exists_congr fun k => ?_
  rw [isum_swap hd, isum_swap hd]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  omega

private theorem eastAce_map_not (hd : d ∈ deals n) (hn : 1 ≤ n) :
    eastAce n (d.map not) = !eastAce n d := by
  have hd' := map_not_mem_deals hd
  have a := A_map_not hd n n
  have p := A_pm hd (i := n) (j := n) (by omega) le_rfl (by omega) le_rfl
  by_cases hE : eastAce n d = true
  · have h1 := (eastAce_iff hd hn).1 hE
    have : eastAce n (d.map not) = false := by
      by_contra hc
      have := (eastAce_iff hd' hn).1 (by simpa using hc)
      omega
    simp [this, hE]
  · have hE' : eastAce n d = false := by simpa using hE
    have h1 : A n d n n ≠ -1 := fun h => hE ((eastAce_iff hd hn).2 h)
    have : eastAce n (d.map not) = true := (eastAce_iff hd' hn).2 (by omega)
    simp [this, hE']

private theorem Eall (hd : d ∈ deals n) :
    (condE1 n (d.map not) && condE2 n (d.map not) && condE3 n (d.map not)) = true ↔
      (condW1 n d && condW2 n d && condW3 n d) = true := by
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h1' := (E1s hd).1 h1
    exact ⟨⟨h1', (E2s hd).1 h2⟩, (E3s hd h1').1 h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨(E1s hd).2 h1, (E2s hd).2 h2⟩, (E3s hd h1).2 h3⟩

private theorem Wall (hd : d ∈ deals n) :
    (condW1 n (d.map not) && condW2 n (d.map not) && condW3 n (d.map not)) = true ↔
      (condE1 n d && condE2 n d && condE3 n d) = true := by
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h1' := (W1s hd).1 h1
    exact ⟨⟨h1', (W2s hd).1 h2⟩, (W3s hd h1').1 h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨(W1s hd).2 h1, (W2s hd).2 h2⟩, (W3s hd h1).2 h3⟩

theorem H_map_not (hd : d ∈ deals n) : H n (d.map not) = -H n d := by
  have hlo := Hlo_map_not hd
  have hhi := Hhi_map_not hd
  by_cases heq : Hlo n d = Hhi n d
  · have : Hlo n (d.map not) = Hhi n (d.map not) := by omega
    unfold H
    rw [ite_eq_left this, ite_eq_left heq]; omega
  · have hn : 1 ≤ n := by
      by_contra hn
      have hb := Hbars_bounds hd
      have : n = 0 := by omega
      subst this
      simp at hb; omega
    have hne : ¬ Hlo n (d.map not) = Hhi n (d.map not) := by omega
    have ac := eastAce_map_not hd hn
    have EA := Eall hd
    have WA := Wall hd
    unfold H
    rw [ite_eq_right hne, ite_eq_right heq, ac]
    by_cases hE : eastAce n d = true
    · rw [hE]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      by_cases hc : (condE1 n d && condE2 n d && condE3 n d) = true
      · rw [ite_eq_left hc, ite_eq_left (WA.2 hc)]; omega
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (WA.1 h))]; omega
    · have hE' : eastAce n d = false := by simpa using hE
      rw [hE']
      simp only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
      by_cases hc : (condW1 n d && condW2 n d && condW3 n d) = true
      · rw [ite_eq_left hc, ite_eq_left (EA.2 hc)]; omega
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (EA.1 h))]; omega

theorem isDel_map_not {d' : List Bool} {i j : Int} (h : IsDel n d d' i j) :
    IsDel n (d.map not) (d'.map not) j i where
  mem := map_not_mem_deals h.mem
  mem' := map_not_mem_deals h.mem'
  i1 := h.j1
  i2 := h.j2
  j1 := h.i1
  j2 := h.i2
  entry p q hp1 hp2 hq1 hq2 := by
    rw [A_map_not h.mem', A_map_not h.mem, h.entry q p hq1 hq2 hp1 hp2]

end W91
end Whist
