import Whist.W91.Lib

/-!
# Theorem 9.1, Case I (Wästlund §9.3): West secures `H̄`

`CaseI_W`: West on lead, `n + 1 ≡ H̄ (mod 2)`. `CaseI_E`: East on lead, `n + 1 ≡ H̲ (mod 2)`.
In the other parities the `H̄` target equals the `H̲` one, which `P82` covers.

Helpers (namespace `CaseI`): `T_F1`, `T_F2`, `sum_F3`, `T_F4` compare diagonal sums of the
remaining deal `d'` with those of `d` through `IsDel.entry` and the staircase property; they
replace Wästlund's Lemma 5.1 and Lemma 9.3 (the latter is not needed: `T_F2` is valid for every
reply `j`, losing at most one unit at the boundary, which the negative entry absorbs).
-/

namespace Whist
namespace W91
namespace CaseI

theorem sumFrom_le {f g : Int → Int} : ∀ {lo : Int} {c : Nat},
    (∀ x, lo ≤ x → x < lo + c → f x ≤ g x) → sumFrom f lo c ≤ sumFrom g lo c
  | _, 0, _ => le_refl _
  | lo, c + 1, h => by
    simp only [sumFrom]
    have h1 := h lo le_rfl (by omega)
    have h2 := sumFrom_le (f := f) (g := g) (lo := lo + 1) (c := c)
      (fun x hx1 hx2 => h x (by omega) (by omega))
    omega

theorem sumFrom_add_fun (f g : Int → Int) : ∀ (lo : Int) (c : Nat),
    sumFrom (fun x => f x + g x) lo c = sumFrom f lo c + sumFrom g lo c
  | _, 0 => rfl
  | lo, c + 1 => by
    simp only [sumFrom]
    rw [sumFrom_add_fun f g (lo + 1) c]; ring

theorem sumFrom_ind (e : Int) : ∀ (lo : Int) (c : Nat),
    sumFrom (fun x => if x = e then (1 : Int) else 0) lo c = if lo ≤ e ∧ e < lo + c then 1 else 0
  | lo, 0 => by simp [sumFrom]
  | lo, c + 1 => by
    simp only [sumFrom]
    rw [sumFrom_ind e (lo + 1) c]
    split_ifs <;> omega

theorem isum_le {lo hi : Int} {f g : Int → Int} (h : ∀ x, lo ≤ x → x ≤ hi → f x ≤ g x) :
    isum lo hi f ≤ isum lo hi g :=
  sumFrom_le (fun x h1 h2 => h x h1 (by omega))

theorem isum_add_fun {lo hi : Int} (f g : Int → Int) :
    isum lo hi (fun x => f x + g x) = isum lo hi f + isum lo hi g :=
  sumFrom_add_fun f g _ _

theorem isum_ind_le (lo hi e : Int) :
    isum lo hi (fun x => if x = e then (1 : Int) else 0) ≤ 1 := by
  unfold isum
  rw [sumFrom_ind]; split_ifs <;> omega

theorem isum_split (n : Nat) (h : Int → Int) {i : Int} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) :
    isum 1 ((n + 1 : Nat) : Int) h
      = h i + isum 1 (n : Int) (fun p => h (if p < i then p else p + 1)) := by
  unfold isum
  obtain ⟨a, ha⟩ : ∃ a : Nat, (a : Int) = i - 1 := ⟨(i - 1).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : Nat, (b : Int) = n + 1 - i := ⟨(n + 1 - i).toNat, by omega⟩
  have e1 : ((((n + 1 : Nat) : Int)) + 1 - 1).toNat = a + (b + 1) := by omega
  have e2 : (((n : Int)) + 1 - 1).toNat = a + b := by omega
  have e3 : (1 : Int) + a = i := by omega
  have L : sumFrom h 1 (a + (b + 1)) = sumFrom h 1 a + (h i + sumFrom h (i + 1) b) := by
    rw [sumFrom_add, e3]
    simp only [sumFrom]
  have R : sumFrom (fun p => h (if p < i then p else p + 1)) 1 (a + b)
      = sumFrom h 1 a + sumFrom h (i + 1) b := by
    rw [sumFrom_add, e3]
    congr 1
    · apply sumFrom_congr
      intro x hx1 hx2
      have : x < i := by omega
      simp [this]
    · rw [sumFrom_shift h 1 i b]
      apply sumFrom_congr
      intro x hx1 hx2
      have : ¬ x < i := by omega
      simp [this]
  rw [e1, e2, L, R]; ring


variable {n : Nat} {d d' : List Bool}

theorem A_le_left {m : Nat} {e : List Bool} (he : e ∈ deals m) {a b c : Int} (ha1 : 1 ≤ a)
    (ha2 : a ≤ m) (hb : 1 ≤ b) (hbc : b ≤ c) (hc : c ≤ m) : A m e a c ≤ A m e a b := by
  have h1 := A_bounds m e a b
  rcases A_pm he ha1 ha2 (by omega) hc with h | h
  · have := A_mono he ha1 le_rfl ha2 hb hbc hc h
    omega
  · omega

theorem term_F1 {i j : Int} (h : IsDel n d d' i j)
    (hmin : ∀ p q : Int, 1 ≤ p → p < i → j ≤ q → q ≤ n + 1 → A (n + 1) d p q = -1)
    {k p : Int} (hk : 0 ≤ k) (hp1 : 1 ≤ p) (hp2 : p ≤ n) :
    A (n + 1) d (if p < i then p else p + 1) ((if p < i then p else p + 1) + k)
      ≤ A n d' p (p + k) := by
  have := h.j2; have := h.i2; have := h.j1; have := h.i1
  by_cases hpi : p < i
  · simp only [hpi, ↓reduceIte]
    by_cases hq : p + k ≤ n
    · rw [h.entry p (p + k) hp1 hp2 (by omega) hq]
      simp only [hpi, ↓reduceIte]
      by_cases hqj : p + k < j
      · simp only [hqj, ↓reduceIte]; exact le_refl _
      · simp only [hqj, ↓reduceIte]
        rw [hmin p (p + k) hp1 hpi (by omega) (by omega),
          hmin p (p + k + 1) hp1 hpi (by omega) (by omega)]
    · rw [A_out (n := n) (d := d') (by omega)]
      by_cases hq2 : p + k ≤ n + 1
      · rw [hmin p (p + k) hp1 hpi (by omega) (by omega)]; omega
      · rw [A_out (n := n + 1) (d := d) (by omega)]
  · simp only [hpi, ↓reduceIte]
    by_cases hq : p + k ≤ n
    · rw [h.entry p (p + k) hp1 hp2 (by omega) hq]
      simp only [hpi, ↓reduceIte]
      by_cases hqj : p + k < j
      · simp only [hqj, ↓reduceIte]
        rw [show p + 1 + k = (p + k) + 1 by ring]
        exact A_le_left h.mem (by omega) (by omega) (by omega) (by omega) (by omega)
      · simp only [hqj, ↓reduceIte]
        rw [show p + 1 + k = (p + k) + 1 by ring]
    · rw [A_out (n := n) (d := d') (by omega), A_out (n := n + 1) (d := d) (by omega)]

theorem term_F2 {i j : Int} (h : IsDel n d d' i j) {k p : Int} (hk : 1 ≤ k) (hp1 : 1 ≤ p)
    (hp2 : p ≤ n) :
    A (n + 1) d (if p < i then p else p + 1) ((if p < i then p else p + 1) + k)
      ≤ A n d' p (p + (k - 1)) + (if p = n + 1 - k then 1 else 0) := by
  have := h.j2; have := h.i2; have := h.j1; have := h.i1
  by_cases hpi : p < i
  · simp only [hpi, ↓reduceIte]
    by_cases hq : p + (k - 1) ≤ n
    · rw [h.entry p (p + (k - 1)) hp1 hp2 (by omega) hq]
      simp only [hpi, ↓reduceIte]
      have e1 : (0 : Int) ≤ (if p = n + 1 - k then 1 else 0) := by split_ifs <;> omega
      have e2 : A (n + 1) d p (p + k)
          ≤ A (n + 1) d p (if p + (k - 1) < j then p + (k - 1) else p + (k - 1) + 1) := by
        apply A_le_left h.mem (by omega) (by omega)
        · split_ifs <;> omega
        · split_ifs <;> omega
        · omega
      omega
    · rw [A_out (n := n) (d := d') (by omega), A_out (n := n + 1) (d := d) (by omega)]
      split_ifs <;> omega
  · simp only [hpi, ↓reduceIte]
    by_cases hq : p + (k - 1) ≤ n
    · rw [h.entry p (p + (k - 1)) hp1 hp2 (by omega) hq]
      simp only [hpi, ↓reduceIte]
      by_cases hc : p + 1 + k ≤ n + 1
      · have e1 : (0 : Int) ≤ (if p = n + 1 - k then 1 else 0) := by split_ifs <;> omega
        have e2 : A (n + 1) d (p + 1) (p + 1 + k)
            ≤ A (n + 1) d (p + 1) (if p + (k - 1) < j then p + (k - 1) else p + (k - 1) + 1) := by
          apply A_le_left h.mem (by omega) (by omega)
          · split_ifs <;> omega
          · split_ifs <;> omega
          · omega
        omega
      · rw [A_out (n := n + 1) (d := d) (by omega)]
        have e1 : (if p = n + 1 - k then 1 else 0) = (1 : Int) := by
          exact ite_eq_left_iff.2 (fun hh => absurd (by omega) hh)
        have e2 := A_bounds (n + 1) d (p + 1) (if p + (k - 1) < j then p + (k - 1) else p + (k - 1) + 1)
        omega
    · rw [A_out (n := n) (d := d') (by omega), A_out (n := n + 1) (d := d) (by omega)]
      split_ifs <;> omega

theorem term_F3 {i j : Int} (h : IsDel n d d' i j) {p : Int} (hp1 : 1 ≤ p) (hp2 : p ≤ n - 1) :
    A (n + 1) d (if p < i then p else p + 1) ((if p < i then p else p + 1) + 1)
      ≤ A n d' p p := by
  have := h.j2; have := h.i2; have := h.j1; have := h.i1
  rw [h.entry p p hp1 (by omega) hp1 (by omega)]
  apply A_le_left h.mem (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem term_F4 {j : Int} (h : IsDel n d d' 1 j)
    (hmin : ∀ p q : Int, 1 ≤ p → p ≤ n → j ≤ q → q ≤ n + 1 → A (n + 1) d p q = -1)
    {k p : Int} (hk : 1 ≤ k) (hp1 : 1 ≤ p) (hp2 : p ≤ n) :
    A (n + 1) d (p + 1) (p + 1 + k) ≤ A n d' p (p + k + 1) := by
  have := h.j2; have := h.i2; have := h.j1; have := h.i1
  by_cases hq : p + k + 1 ≤ n
  · rw [h.entry p (p + k + 1) hp1 hp2 (by omega) hq]
    have hp : ¬ p < 1 := by omega
    simp only [hp, ↓reduceIte]
    by_cases hqj : p + k + 1 < j
    · simp only [hqj, ↓reduceIte]
      rw [show p + 1 + k = p + k + 1 by ring]
    · simp only [hqj, ↓reduceIte]
      rw [hmin (p + 1) (p + 1 + k) (by omega) (by omega) (by omega) (by omega),
        hmin (p + 1) (p + k + 1 + 1) (by omega) (by omega) (by omega) (by omega)]
  · rw [A_out (n := n) (d := d') (by omega)]
    by_cases hc : p + 1 + k ≤ n + 1
    · rw [hmin (p + 1) (p + 1 + k) (by omega) (by omega) (by omega) hc]; omega
    · rw [A_out (n := n + 1) (d := d) (by omega)]


theorem T_F1 {i j : Int} (h : IsDel n d d' i j)
    (hmin : ∀ p q : Int, 1 ≤ p → p < i → j ≤ q → q ≤ n + 1 → A (n + 1) d p q = -1)
    {k : Int} (hk : 0 ≤ k) :
    T (n + 1) d k - A (n + 1) d i (i + k) ≤ T n d' k := by
  have hs := isum_split n (fun p => A (n + 1) d p (p + k)) h.i1 h.i2
  have key := isum_le (lo := 1) (hi := (n : Int))
    (f := fun p => A (n + 1) d (if p < i then p else p + 1) ((if p < i then p else p + 1) + k))
    (g := fun p => A n d' p (p + k)) (fun x h1 h2 => term_F1 h hmin hk h1 h2)
  unfold T
  omega

theorem T_F2 {i j : Int} (h : IsDel n d d' i j) {k : Int} (hk : 1 ≤ k) :
    T (n + 1) d k - A (n + 1) d i (i + k) ≤ T n d' (k - 1) + 1 := by
  have hs := isum_split n (fun p => A (n + 1) d p (p + k)) h.i1 h.i2
  have key := isum_le (lo := 1) (hi := (n : Int))
    (f := fun p => A (n + 1) d (if p < i then p else p + 1) ((if p < i then p else p + 1) + k))
    (g := fun p => A n d' p (p + (k - 1)) + (if p = n + 1 - k then 1 else 0))
    (fun x h1 h2 => term_F2 h hk h1 h2)
  rw [isum_add_fun] at key
  have hi := isum_ind_le 1 (n : Int) (n + 1 - k)
  unfold T
  omega

theorem sum_F3 {i j : Int} (h : IsDel n d d' i j) (hi : i ≤ n) (hn : 2 ≤ n) :
    T (n + 1) d 1 - A (n + 1) d i (i + 1) - 1 ≤ isum 2 ((n : Int) - 1) fun p => A n d' p p := by
  have hs := isum_split n (fun p => A (n + 1) d p (p + 1)) h.i1 h.i2
  set G : Int → Int := fun p => A (n + 1) d (if p < i then p else p + 1)
    ((if p < i then p else p + 1) + 1) with hG
  have hends : isum 1 (n : Int) G = G 1 + isum 2 ((n : Int) - 1) G + G n := by
    unfold isum
    rw [show ((n : Int) + 1 - 1).toNat = n by omega,
      show ((n : Int) - 1 + 1 - 2).toNat = n - 2 by omega]
    exact sumFrom_ends G n hn
  have hGn : G n = 0 := by
    simp only [hG]
    have : ¬ (n : Int) < i := by omega
    simp only [this, ↓reduceIte]
    exact A_out (n := n + 1) (d := d) (by omega)
  have hG1 : G 1 ≤ 1 := (A_bounds _ _ _ _).2
  have key := isum_le (lo := 2) (hi := (n : Int) - 1) (f := G)
    (g := fun p => A n d' p p) (fun x h1 h2 => term_F3 h (by omega) (by omega))
  unfold T
  omega

theorem T_F4 {j : Int} (h : IsDel n d d' 1 j)
    (hmin : ∀ p q : Int, 1 ≤ p → p ≤ n → j ≤ q → q ≤ n + 1 → A (n + 1) d p q = -1)
    {k : Int} (hk : 1 ≤ k) :
    T (n + 1) d k - A (n + 1) d 1 (1 + k) ≤ T n d' (k + 1) := by
  have hs := isum_split n (fun p => A (n + 1) d p (p + k)) h.i1 h.i2
  have key := isum_le (lo := 1) (hi := (n : Int))
    (f := fun p => A (n + 1) d (if p < 1 then p else p + 1) ((if p < 1 then p else p + 1) + k))
    (g := fun p => A n d' p (p + (k + 1)))
    (fun x h1 h2 => by
      have hx : ¬ x < 1 := by omega
      simp only [hx, ↓reduceIte]
      rw [show x + (k + 1) = x + k + 1 by ring]
      exact term_F4 h hmin hk h1 h2)
  unfold T
  omega


theorem sumFrom_all_one {f : Int → Int} : ∀ {lo : Int} {c : Nat},
    (∀ x, lo ≤ x → x < lo + c → f x = 1) → sumFrom f lo c = c
  | _, 0, _ => rfl
  | lo, c + 1, h => by
    simp only [sumFrom]
    rw [h lo le_rfl (by omega),
      sumFrom_all_one (fun x h1 h2 => h x (by omega) (by omega))]
    push_cast; ring

theorem T_zero {m : Nat} {e : List Bool} {k : Int} (hk : (m : Int) ≤ k) : T m e k = 0 := by
  unfold T isum
  apply sumFrom_eq_zero
  intro x h1 h2
  exact A_out (n := m) (d := e) (by omega)

theorem exists_min {P : Int → Prop} (h : ∃ p : Int, 1 ≤ p ∧ P p) :
    ∃ i : Int, 1 ≤ i ∧ P i ∧ ∀ p : Int, 1 ≤ p → p < i → ¬ P p := by
  classical
  obtain ⟨p, hp1, hp⟩ := h
  have hex : ∃ t : Nat, P ((t : Int) + 1) := ⟨(p - 1).toNat, by
    rw [show (((p - 1).toNat : Nat) : Int) + 1 = p by omega]; exact hp⟩
  refine ⟨(Nat.find hex : Int) + 1, by omega, Nat.find_spec hex, ?_⟩
  intro q hq1 hq2 hPq
  have := Nat.find_min hex (m := (q - 1).toNat) (by omega)
  exact this (by rw [show (((q - 1).toNat : Nat) : Int) + 1 = q by omega]; exact hPq)

theorem eastAce_del {i j : Int} (h : IsDel n d d' i j) (hi : i ≤ n) (hn : 1 ≤ n)
    (hE : eastAce (n + 1) d = false) : eastAce n d' = false := by
  have hA : A (n + 1) d ((n + 1 : Nat) : Int) ((n + 1 : Nat) : Int) = 1 := by
    rcases A_pm h.mem (i := ((n + 1 : Nat) : Int)) (j := ((n + 1 : Nat) : Int))
      (by omega) (by omega) (by omega) (by omega) with e | e
    · exact e
    · exact absurd ((eastAce_iff h.mem (by omega)).2 e) (by rw [hE]; simp)
  by_contra hcon
  have hT : eastAce n d' = true := by simpa using hcon
  have e := (eastAce_iff h.mem' hn).1 hT
  rw [h.entry n n (by omega) le_rfl (by omega) le_rfl] at e
  have hnn : ¬ (n : Int) < i := by omega
  simp only [hnn, ↓reduceIte] at e
  have := A_mono h.mem (i := ((n + 1 : Nat) : Int)) (j := ((n + 1 : Nat) : Int))
    (i' := (n : Int) + 1) (j' := if (n : Int) < j then n else n + 1) (by omega) (by omega)
    (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega) hA
  rw [e] at this
  omega

theorem H_eq_Hhi_of_pos {m : Nat} {e : List Bool} (hE : eastAce m e = false)
    (hlo : 0 < Hlo m e) : H m e = Hhi m e := by
  unfold H
  by_cases h1 : Hlo m e = Hhi m e
  · simp only [h1, ↓reduceIte]
  · simp only [h1, hE, ↓reduceIte, Bool.false_eq_true]
    have : condW1 m e = false := by simp [condW1]; omega
    simp [this]

theorem H_eq_Hhi_of_W2 {m : Nat} {e : List Bool} (hE : eastAce m e = false)
    (hlo : Hlo m e = 0) (h2 : 0 < isum 2 ((m : Int) - 1) fun p => A m e p p) :
    H m e = Hhi m e := by
  unfold H
  by_cases h1 : Hlo m e = Hhi m e
  · simp only [h1, ↓reduceIte]
  · simp only [h1, hE, ↓reduceIte, Bool.false_eq_true]
    have : condW2 m e = false := by
      simp only [condW2, hlo]
      simpa using h2
    simp [this]

theorem Tpos {e : List Bool} (he : e ∈ deals n) {k : Int} (hk1 : -(n : Int) < k) (hkn : k < n)
    (hT : 0 < T n e k) : k ≤ Hlo n e ∧ k + 1 ≤ Hhi n e := by
  have h1 := le_Hlo_of_T_nonneg he hk1 hkn hT.le
  have hlohi := Hlo_le_Hhi he
  refine ⟨h1, ?_⟩
  by_contra hcon
  have hhi : Hhi n e ≤ k := by omega
  rcases lt_or_eq_of_le hhi with h | h
  · have := T_neg_of_Hhi_lt he h hkn; omega
  · have := T_Hhi_nonpos he (by omega) (by omega); rw [h] at this; omega

theorem H_ge {e : List Bool} (he : e ∈ deals n) (hE : eastAce n e = false) {k : Int}
    (hk1 : 1 ≤ k) (hkn : k < n) (hT : 0 < T n e k) : k + 1 ≤ H n e := by
  have := Tpos he (by omega) hkn hT
  rw [H_eq_Hhi_of_pos hE (by omega)]
  omega


end CaseI

open CaseI

theorem CaseI_W {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1))
    (hne : Hlo (n + 1) d ≠ Hhi (n + 1) d) (hc : ClassI (n + 1) d)
    (hpar : ((n : Int) + 1 + Hhi (n + 1) d) % 2 = 0) :
    LeadGe n d (F (n + 1) (Hhi (n + 1) d)) := by
  obtain ⟨hhi, hlo_gt, hhi_lt, hTpos, hTneg⟩ := Hbars_split hd hne
  obtain ⟨hE, hW1⟩ := hc
  have hL1 : 1 ≤ Hlo (n + 1) d := by simp [condW1] at hW1; omega
  have hTpar := T_parity hd (k := Hlo (n + 1) d) (by omega) (by omega)
  generalize Hlo (n + 1) d = L at *
  have hn : 2 ≤ n := by omega
  obtain ⟨i, hi1, hin, hkey⟩ : ∃ i : Int, 1 ≤ i ∧ i ≤ n ∧
      2 ≤ T (n + 1) d L - A (n + 1) d i (i + L) := by
    by_cases hex : ∃ p : Int, 1 ≤ p ∧ p ≤ n + 1 - L ∧ A (n + 1) d p (p + L) = -1
    · obtain ⟨p, hp1, hp2, hp⟩ := hex
      exact ⟨p, hp1, by omega, by omega⟩
    · push Not at hex
      have hall : ∀ p : Int, 1 ≤ p → p ≤ n + 1 - L → A (n + 1) d p (p + L) = 1 := by
        intro p hp1 hp2
        rcases A_pm hd (i := p) (j := p + L) hp1 (by omega) (by omega) (by omega) with e | e
        · exact e
        · exact absurd e (hex p hp1 hp2)
      have hT : T (n + 1) d L = n + 1 - L := by
        rw [T_of_nonneg (by omega) (by omega)]
        rw [sumFrom_all_one (c := (((n + 1 : Nat) : Int) - L).toNat)]
        · omega
        · intro x h1 h2
          exact hall x h1 (by omega)
      refine ⟨1, le_rfl, by omega, ?_⟩
      rw [hall 1 le_rfl (by omega), hT]
      omega
  refine ⟨i, hi1, by omega, ?_⟩
  intro j hj1 hj2 d' hdel
  have hEd' : eastAce n d' = false := eastAce_del hdel hin (by omega) hE
  have hi2 : i ≤ (n : Int) + 1 := by omega
  unfold payD
  rcases A_pm hd hi1 (by omega) hj1 (by omega) with hA | hA
  · simp only [hA, ↓reduceIte]
    have hF2 := T_F2 hdel (k := L) (by omega)
    have hb := Tpos hdel.mem' (k := L - 1) (by omega) (by omega) (by omega)
    have hH' : H n d' = Hhi n d' := by
      by_cases h1 : 1 ≤ Hlo n d'
      · exact H_eq_Hhi_of_pos hEd' (by omega)
      · have hlo0 : Hlo n d' = 0 := by omega
        apply H_eq_Hhi_of_W2 hEd' hlo0
        have := sum_F3 hdel hin hn
        have hL : L = 1 := by omega
        subst hL
        omega
    rw [hH']
    have := hb.2
    unfold F; omega
  · have hne1 : ¬ A (n + 1) d i j = 1 := by omega
    simp only [hne1, ↓reduceIte]
    have hmin : ∀ p q : Int, 1 ≤ p → p < i → j ≤ q → q ≤ n + 1 → A (n + 1) d p q = -1 := by
      intro p q hp hpi hjq hq
      rcases A_pm hd (i := p) (j := q) hp (by omega) (by omega) (by omega) with e | e
      · have := A_mono hd hp (by omega) hi2 hj1 hjq hq e
        omega
      · exact e
    have hF1 := T_F1 hdel hmin (k := L) (by omega)
    have := H_ge hdel.mem' hEd' (k := L) (by omega) (by omega) (by omega)
    unfold F; omega

theorem CaseI_E {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1))
    (hne : Hlo (n + 1) d ≠ Hhi (n + 1) d) (hc : ClassI (n + 1) d)
    (hpar : ((n : Int) + 1 + Hlo (n + 1) d) % 2 = 0) :
    SecondGe n d (G (n + 1) (Hhi (n + 1) d)) := by
  obtain ⟨hhi, hlo_gt, hhi_lt, hTpos, hTneg⟩ := Hbars_split hd hne
  obtain ⟨hE, hW1⟩ := hc
  have hL1 : 1 ≤ Hlo (n + 1) d := by simp [condW1] at hW1; omega
  have hTpar := T_parity hd (k := Hlo (n + 1) d) (by omega) (by omega)
  generalize Hlo (n + 1) d = L at *
  have hn : 2 ≤ n := by omega
  intro j hj1 hj2
  by_cases hex : ∃ p : Int, 1 ≤ p ∧ p ≤ n ∧ A (n + 1) d p j = 1
  · obtain ⟨i, hi1, ⟨hi2, hAi⟩, hminp⟩ :=
      exists_min (P := fun p => p ≤ n ∧ A (n + 1) d p j = 1) (by
        obtain ⟨p, h1, h2, h3⟩ := hex; exact ⟨p, h1, h2, h3⟩)
    refine ⟨i, hi1, by omega, ?_⟩
    intro d' hdel
    have hEd' : eastAce n d' = false := eastAce_del hdel hi2 (by omega) hE
    unfold payD
    simp only [hAi, ↓reduceIte]
    have hmin : ∀ p q : Int, 1 ≤ p → p < i → j ≤ q → q ≤ n + 1 → A (n + 1) d p q = -1 := by
      intro p q hp hpi hjq hq
      rcases A_pm hd (i := p) (j := q) hp (by omega) (by omega) (by omega) with e | e
      · have h2 := A_mono hd hp le_rfl (by omega) hj1 hjq hq e
        exact absurd ⟨by omega, h2⟩ (hminp p hp hpi)
      · exact e
    have hF1 := T_F1 hdel hmin (k := L) (by omega)
    have hb := (A_bounds (n + 1) d i (i + L)).2
    have := H_ge hdel.mem' hEd' (k := L) (by omega) (by omega) (by omega)
    unfold G F; omega
  · push Not at hex
    have hA1 : A (n + 1) d 1 j = -1 := by
      rcases A_pm hd (i := 1) (j := j) le_rfl (by omega) hj1 (by omega) with e | e
      · exact absurd e (hex 1 le_rfl (by omega))
      · exact e
    have hmin : ∀ p q : Int, 1 ≤ p → p ≤ n → j ≤ q → q ≤ n + 1 → A (n + 1) d p q = -1 := by
      intro p q hp hpn hjq hq
      rcases A_pm hd (i := p) (j := q) hp (by omega) (by omega) (by omega) with e | e
      · have h2 := A_mono hd hp le_rfl (by omega) hj1 hjq hq e
        exact absurd h2 (hex p hp hpn)
      · exact e
    refine ⟨1, le_rfl, by omega, ?_⟩
    intro d' hdel
    have hEd' : eastAce n d' = false := eastAce_del hdel (by omega) (by omega) hE
    unfold payD
    have hne1 : ¬ A (n + 1) d 1 j = 1 := by omega
    simp only [hne1, ↓reduceIte]
    have hF4 := T_F4 hdel hmin (k := L) (by omega)
    have hb := (A_bounds (n + 1) d 1 (1 + L)).2
    have hLn : L + 1 < n := by
      by_contra hcon
      have := T_zero (m := n) (e := d') (k := L + 1) (by omega)
      omega
    have := H_ge hdel.mem' hEd' (k := L + 1) (by omega) hLn (by omega)
    unfold G F; omega

end W91
end Whist
