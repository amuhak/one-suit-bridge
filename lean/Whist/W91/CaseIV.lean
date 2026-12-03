import Whist.W91.Lib

/-!
# Theorem 9.1, Case IV (Wästlund §9.3): West secures `H̄`

`CaseIV_W`: West on lead, `n + 1 ≡ H̄ (mod 2)`. `CaseIV_E`: East on lead, `n + 1 ≡ H̲ (mod 2)`.
In the other parities the `H̄` target equals the `H̲` one, which `P82` covers.
-/

namespace Whist
namespace W91
namespace CaseIV

/-! ## Sums -/

theorem isum_succ {lo hi : Int} (h : lo ≤ hi + 1) (f : Int → Int) :
    isum lo (hi + 1) f = isum lo hi f + f (hi + 1) := by
  unfold isum
  rw [show (hi + 1 + 1 - lo).toNat = (hi + 1 - lo).toNat + 1 by omega, sumFrom_add, sumFrom_one,
    show lo + ((hi + 1 - lo).toNat : Nat) = hi + 1 by omega]

theorem isum_peel {lo hi : Int} (h : lo ≤ hi) (f : Int → Int) :
    isum lo hi f = f lo + isum (lo + 1) hi f := by
  unfold isum
  rw [show (hi + 1 - lo).toNat = (hi + 1 - (lo + 1)).toNat + 1 by omega]
  simp [sumFrom]

theorem isum_split {lo m hi : Int} (h1 : lo ≤ m + 1) (h2 : m ≤ hi) (f : Int → Int) :
    isum lo hi f = isum lo m f + isum (m + 1) hi f := by
  unfold isum
  rw [show (hi + 1 - lo).toNat = (m + 1 - lo).toNat + (hi + 1 - (m + 1)).toNat by omega,
    sumFrom_add, show lo + ((m + 1 - lo).toNat : Nat) = m + 1 by omega]

theorem isum_congr {lo hi : Int} {f g : Int → Int} (h : ∀ i, lo ≤ i → i ≤ hi → f i = g i) :
    isum lo hi f = isum lo hi g := by
  unfold isum
  exact sumFrom_congr fun i h1 h2 => h i h1 (by omega)

theorem sumFrom_mono {f g : Int → Int} : ∀ {lo : Int} {c : Nat},
    (∀ i, lo ≤ i → i < lo + c → f i ≤ g i) → sumFrom f lo c ≤ sumFrom g lo c
  | _, 0, _ => le_refl _
  | lo, c + 1, h => by
    simp only [sumFrom]
    have h1 := h lo le_rfl (by omega)
    have h2 := sumFrom_mono (f := f) (g := g) (lo := lo + 1) (c := c)
      (fun i h1 h2 => h i (by omega) (by omega))
    omega

theorem isum_mono {lo hi : Int} {f g : Int → Int} (h : ∀ i, lo ≤ i → i ≤ hi → f i ≤ g i) :
    isum lo hi f ≤ isum lo hi g := by
  unfold isum
  exact sumFrom_mono fun i h1 h2 => h i h1 (by omega)

theorem isum_shift (lo hi s : Int) (f : Int → Int) :
    isum (lo + s) (hi + s) f = isum lo hi (fun i => f (i + s)) := by
  unfold isum
  rw [show (hi + s + 1 - (lo + s)).toNat = (hi + 1 - lo).toNat by omega, sumFrom_shift]

theorem sumFrom_parity {f : Int → Int} : ∀ {lo : Int} {c : Nat},
    (∀ i, lo ≤ i → i < lo + c → f i = 1 ∨ f i = -1) → (sumFrom f lo c - c) % 2 = 0
  | _, 0, _ => by simp [sumFrom]
  | lo, c + 1, h => by
    simp only [sumFrom]
    have h1 := h lo le_rfl (by omega)
    have h2 := sumFrom_parity (f := f) (lo := lo + 1) (c := c)
      (fun i h1 h2 => h i (by omega) (by omega))
    push_cast
    omega

/-- A sum of `±1` entries has the parity of its length. -/
theorem isum_parity {lo hi : Int} {f : Int → Int} (hlh : lo ≤ hi + 1)
    (h : ∀ i, lo ≤ i → i ≤ hi → f i = 1 ∨ f i = -1) : (isum lo hi f - (hi + 1 - lo)) % 2 = 0 := by
  unfold isum
  have := sumFrom_parity (f := f) (lo := lo) (c := (hi + 1 - lo).toNat)
    (fun i h1 h2 => h i h1 (by omega))
  rw [show (((hi + 1 - lo).toNat : Nat) : Int) = hi + 1 - lo by omega] at this
  exact this

/-- Replacing the deleted row: telescoping of `g p = f p (p < r), f (p + 1) (p ≥ r)`. -/
theorem isum_step_eq (f : Int → Int) (r a : Int) (har : a ≤ r) : ∀ t : Nat,
    isum a (r - 1 + t) (fun p => if p < r then f p else f (p + 1)) =
      isum a (r - 1 + t) f + f (r - 1 + t + 1) - f r
  | 0 => by
    rw [isum_congr (g := f)]
    · simp only [Nat.cast_zero, add_zero]
      rw [show r - 1 + 1 = r by omega]; omega
    · intro i _ h2; simp only [Nat.cast_zero, add_zero] at h2
      rw [if_pos (by omega)]
  | t + 1 => by
    have ih := isum_step_eq f r a har t
    rw [show r - 1 + ((t + 1 : Nat) : Int) = (r - 1 + t) + 1 by push_cast; ring,
      isum_succ (by omega), isum_succ (by omega), ih, if_neg (by omega)]
    omega

theorem isum_step_ge (f : Int → Int) (hf : ∀ x, f x ≤ 1) (r a b : Int) (hab : a ≤ b + 1) :
    isum a b f + f (b + 1) - 1 ≤ isum a b (fun p => if p < r then f p else f (p + 1)) := by
  have key : ∀ r' : Int, a ≤ r' → r' ≤ b + 1 → (∀ p, a ≤ p → p ≤ b → ((p < r) ↔ (p < r'))) →
      isum a b f + f (b + 1) - 1 ≤ isum a b (fun p => if p < r then f p else f (p + 1)) := by
    intro r' h1 h2 h3
    have e : isum a b (fun p => if p < r then f p else f (p + 1)) =
        isum a b (fun p => if p < r' then f p else f (p + 1)) := by
      apply isum_congr
      intro i hi1 hi2
      by_cases hh : i < r
      · simp only [hh, (h3 i hi1 hi2).1 hh, if_true]
      · have : ¬ i < r' := fun h => hh ((h3 i hi1 hi2).2 h)
        simp only [hh, this, if_false]
    rw [e]
    obtain ⟨t, ht⟩ : ∃ t : Nat, b = r' - 1 + t := ⟨(b - (r' - 1)).toNat, by omega⟩
    subst ht
    rw [isum_step_eq f r' a h1 t]
    have := hf r'
    omega
  by_cases hr1 : r ≤ a
  · exact key a le_rfl (by omega) (fun p hp _ => by omega)
  · by_cases hr2 : b + 1 ≤ r
    · exact key (b + 1) (by omega) le_rfl (fun p _ hp => by omega)
    · exact key r (by omega) (by omega) (fun p _ _ => Iff.rfl)

/-! ## Entries of `A` -/

theorem A_le {n : Nat} {d : List Bool} (hd : d ∈ deals n) {i i' j j' : Int} (hi1 : 1 ≤ i)
    (hii : i ≤ i') (hi' : i' ≤ n) (hj' : 1 ≤ j') (hjj : j' ≤ j) (hj : j ≤ n) :
    A n d i j ≤ A n d i' j' := by
  rcases A_pm hd hi1 (by omega) (by omega) hj with h | h
  · have := A_mono hd hi1 hii hi' hj' hjj hj h
    omega
  · have := A_bounds n d i' j'
    omega

theorem A_le_one (n : Nat) (d : List Bool) (i j : Int) : A n d i j ≤ 1 := (A_bounds n d i j).2

/-! ## Diagonal sums as windows -/

theorem T_nonneg_isum {n : Nat} {d : List Bool} {k : Int} (hk : 0 ≤ k) (hkn : k < n) :
    T n d k = isum 1 (n - k) (fun i => A n d i (i + k)) := by
  rw [T_of_nonneg hk hkn]
  unfold isum
  rw [show ((n : Int) - k + 1 - 1).toNat = ((n : Int) - k).toNat by omega]

theorem T_nonpos_isum {n : Nat} {d : List Bool} {k : Int} (hk : k ≤ 0) (hkn : -(n : Int) < k) :
    T n d k = isum 1 (n + k) (fun j => A n d (j - k) j) := by
  rw [T_of_nonpos hk hkn]
  unfold isum
  rw [show ((n : Int) + k + 1 - 1).toNat = ((n : Int) + k).toNat by omega]

/-! ## Lower bounds on `H` -/

theorem Hhi_gt_of_T_pos {n : Nat} {d : List Bool} (hd : d ∈ deals n) {k : Int}
    (h1 : -(n : Int) < k) (h2 : k < n) (hT : 0 < T n d k) : k < Hhi n d := by
  by_contra hc
  rcases lt_or_eq_of_le (not_lt.mp hc) with h | h
  · have := T_neg_of_Hhi_lt hd h h2
    omega
  · have h3 := Hbars_bounds hd
    have := T_Hhi_nonpos hd (by omega) (by omega)
    rw [h] at this
    omega

/-- Criterion for `t ≤ H n d`. -/
theorem H_ge_of {n : Nat} {d : List Bool} (hd : d ∈ deals n) {t : Int} (hlo : t - 1 ≤ Hlo n d)
    (hhi : t ≤ Hhi n d)
    (hc : t ≤ Hlo n d ∨
      (eastAce n d = true ∧ condE1 n d = true ∧ condE2 n d = true ∧ condE3 n d = true) ∨
      (eastAce n d = false ∧
        (condW1 n d = false ∨ condW2 n d = false ∨ condW3 n d = false))) : t ≤ H n d := by
  have hb := Hlo_le_Hhi hd
  unfold H
  by_cases h : Hlo n d = Hhi n d
  · rw [if_pos h]; omega
  · rw [if_neg h]
    rcases hc with hc | ⟨he, h1, h2, h3⟩ | ⟨he, hc⟩
    · split_ifs <;> omega
    · rw [if_pos he, h1, h2, h3]; simpa using hhi
    · rw [he]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hc with hc | hc | hc <;> simp [hc] <;> omega


/-! ## Lemma 9.2 -/

/-- The two sums of condition E3 (diagonals `l` and `l + 1`). -/
def S1 (N : Nat) (d : List Bool) (l k : Int) : Int := isum 2 (2 * k) fun i => A N d i (i + l)
def S2 (N : Nat) (d : List Bool) (l k : Int) : Int :=
  isum (2 * k + 1) (N - (l + 1) - 1) fun i => A N d i (i + (l + 1))

theorem S2_peel {N : Nat} {d : List Bool} {l k : Int} (hk : 2 * k + 2 ≤ N - (l + 1) - 1) :
    S2 N d l k = A N d (2 * k + 1) (2 * k + 1 + (l + 1)) + A N d (2 * k + 2) (2 * k + 2 + (l + 1))
      + S2 N d l (k + 1) := by
  unfold S2
  rw [isum_peel (by omega), isum_peel (by omega),
    show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring]
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring]
  ring

theorem S1_succ {N : Nat} {d : List Bool} {l k : Int} (hk : 1 ≤ k) :
    S1 N d l (k + 1) = S1 N d l k + A N d (2 * k + 1) (2 * k + 1 + l)
      + A N d (2 * k + 2) (2 * k + 2 + l) := by
  unfold S1
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, isum_succ (by omega), isum_succ (by omega)]
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring]

theorem S2_empty {N : Nat} {d : List Bool} {l k : Int} (hk : N - (l + 1) - 1 < 2 * k + 1) :
    S2 N d l k = 0 := isum_of_lt hk _

/-- Lemma 9.2 of the paper, in the form needed: some `k` for which both sums are positive and
`A_{2k+1,2k+1+H̄} = 1` (the maximal one). -/
theorem lemma92 {N : Nat} {d : List Bool} (hd : d ∈ deals N) {l : Int} (hl : -1 ≤ l)
    (hpar : ((N : Int) + l) % 2 = 0) (hk : ∃ k, 0 < S1 N d l k ∧ 0 < S2 N d l k) :
    ∃ k, 1 ≤ k ∧ 2 * k + 2 ≤ N - (l + 1) - 1 ∧ 0 < S1 N d l k ∧ 2 ≤ S2 N d l k ∧
      A N d (2 * k + 1) (2 * k + 1 + (l + 1)) = 1 := by
  -- S2 is even whenever its range is nonempty
  have par2 : ∀ k : Int, 1 ≤ k → 2 * k + 1 ≤ N - (l + 1) - 1 → S2 N d l k % 2 = 0 := by
    intro k hk0 hk1
    have := isum_parity (lo := 2 * k + 1) (hi := N - (l + 1) - 1)
      (f := fun i => A N d i (i + (l + 1))) (by omega) (by
        intro i h1 h2
        exact A_pm hd (by omega) (by omega) (by omega) (by omega))
    unfold S2; omega
  have par1 : ∀ k : Int, 1 ≤ k → 2 * k + 1 ≤ N - (l + 1) - 1 → S1 N d l k % 2 = 1 := by
    intro k hk0 hk1
    have := isum_parity (lo := 2) (hi := 2 * k)
      (f := fun i => A N d i (i + l)) (by omega) (by
        intro i h1 h2
        exact A_pm hd (by omega) (by omega) (by omega) (by omega))
    unfold S1; omega
  have key : ∀ M : Nat, ∀ k : Int, N - (l + 1) - 1 - 2 * k ≤ M → 1 ≤ k → 0 < S2 N d l k →
      3 ≤ S1 N d l k + S2 N d l k →
      ∃ k, 1 ≤ k ∧ 2 * k + 2 ≤ N - (l + 1) - 1 ∧ 0 < S1 N d l k ∧ 2 ≤ S2 N d l k ∧
        A N d (2 * k + 1) (2 * k + 1 + (l + 1)) = 1 := by
    intro M
    induction M with
    | zero =>
      intro k hM hk1 hS2 _
      rw [S2_empty (by omega)] at hS2; omega
    | succ M ih =>
      intro k hM hk1 hS2 hS
      have hb : 2 * k + 1 ≤ N - (l + 1) - 1 := by
        by_contra hc; rw [S2_empty (by omega)] at hS2; omega
      have hb2 : 2 * k + 2 ≤ N - (l + 1) - 1 := by omega
      have e2 := S2_peel (d := d) hb2
      have e1 := S1_succ (N := N) (d := d) (l := l) hk1
      have le1 := A_le hd (n := N) (i := 2 * k + 1) (i' := 2 * k + 1) (j := 2 * k + 1 + (l + 1))
        (j' := 2 * k + 1 + l) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
      have le2 := A_le hd (n := N) (i := 2 * k + 2) (i' := 2 * k + 2) (j := 2 * k + 2 + (l + 1))
        (j' := 2 * k + 2 + l) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
      have a1 := A_le_one N d (2 * k + 1) (2 * k + 1 + (l + 1))
      have a2 := A_le_one N d (2 * k + 2) (2 * k + 2 + (l + 1))
      have p2 := par2 k hk1 hb
      by_cases hn : 2 * (k + 1) + 1 ≤ N - (l + 1) - 1
      · have p2' := par2 (k + 1) (by omega) hn
        by_cases hpos : 0 < S2 N d l (k + 1)
        · exact ih (k + 1) (by omega) (by omega) hpos (by omega)
        · have hA := A_pm hd (i := 2 * k + 1) (j := 2 * k + 1 + (l + 1)) (by omega) (by omega)
            (by omega) (by omega)
          refine ⟨k, hk1, hb2, ?_, ?_, ?_⟩
          · omega
          · omega
          · omega
      · have h0 := S2_empty (N := N) (d := d) (l := l) (k := k + 1) (by omega)
        have hA := A_pm hd (i := 2 * k + 1) (j := 2 * k + 1 + (l + 1)) (by omega) (by omega)
          (by omega) (by omega)
        refine ⟨k, hk1, hb2, ?_, ?_, ?_⟩
        · omega
        · omega
        · omega
  obtain ⟨k0, h1, h2⟩ := hk
  have hb : 2 * k0 + 1 ≤ N - (l + 1) - 1 := by
    by_contra hc; rw [S2_empty (by omega)] at h2; omega
  have hk0 : 1 ≤ k0 := by
    by_contra hc
    unfold S1 at h1; rw [isum_of_lt (by omega)] at h1; omega
  have p1 := par1 k0 hk0 hb
  have p2 := par2 k0 hk0 hb
  exact key (N - (l + 1) - 1 - 2 * k0).toNat k0 (by omega) hk0 h2 (by omega)


/-! ## Consequences of class IV -/

theorem classIV_facts {N : Nat} {d : List Bool} (hd : d ∈ deals N) (hN : 1 ≤ N)
    (hne : Hlo N d ≠ Hhi N d) (hc : ClassIV N d) :
    ∃ l : Int, Hlo N d = l ∧ Hhi N d = l + 1 ∧ -1 ≤ l ∧ l + 5 ≤ N ∧ A N d N N = -1 ∧
      0 < T N d l ∧
      0 ≤ (isum 2 (N - 1 - (l + 1)) fun i => A N d i (i + (l + 1))) ∧
      ∃ k, 0 < S1 N d l k ∧ 0 < S2 N d l k := by
  obtain ⟨hE, h1, h2, h3⟩ := hc
  have hs := Hbars_split hd hne
  have hace := (eastAce_iff hd hN).1 hE
  refine ⟨Hlo N d, rfl, hs.1, ?_, ?_, hace, hs.2.2.2.1, ?_, ?_⟩
  · simp only [condE1, decide_eq_true_eq] at h1; omega
  · obtain ⟨k, hk1, hk2⟩ := (condE3_iff h1).1 h3
    rw [hs.1] at hk2
    have hk0 : 1 ≤ k := by
      by_contra hc; rw [isum_of_lt (by omega)] at hk1; omega
    have : 2 * k + 1 ≤ (N : Int) - (Hlo N d + 1) - 1 := by
      by_contra hc; rw [isum_of_lt (by omega)] at hk2; omega
    omega
  · simp only [condE2, decide_eq_true_eq] at h2; rw [hs.1] at h2; exact h2
  · obtain ⟨k, hk1, hk2⟩ := (condE3_iff h1).1 h3
    rw [hs.1] at hk2
    exact ⟨k, hk1, hk2⟩

/-! ## Entries of the deleted matrix -/

theorem entry_cheap {n : Nat} {d d' : List Bool} {m j : Int} (hdel : IsDel n d d' m j)
    (hm : A (n + 1) d m j = 1) (hlow : ∀ p, 1 ≤ p → p < m → A (n + 1) d p j = -1)
    {p q : Int} (hp1 : 1 ≤ p) (hp2 : p ≤ n) (hq1 : 1 ≤ q) (hq2 : q ≤ n) :
    A n d' p q = if p < m ∨ q < j then A (n + 1) d p q else A (n + 1) d (p + 1) (q + 1) := by
  have hd := hdel.mem
  rw [hdel.entry p q hp1 hp2 hq1 hq2]
  have hm1 := hdel.i1
  have hj2 := hdel.j2
  have hj1 := hdel.j1
  by_cases hpm : p < m
  · by_cases hqj : q < j
    · simp [hpm, hqj]
    · have e1 : A (n + 1) d p j = -1 := hlow p hp1 hpm
      have e2 := A_le hd (n := n + 1) (i := p) (i' := p) (j := q) (j' := j) hp1 le_rfl (by omega)
        (by omega) (by omega) (by omega)
      have e3 := A_le hd (n := n + 1) (i := p) (i' := p) (j := q + 1) (j' := j) hp1 le_rfl
        (by omega) (by omega) (by omega) (by omega)
      have := A_bounds (n + 1) d p q
      have := A_bounds (n + 1) d p (q + 1)
      simp [hpm, hqj]; omega
  · by_cases hqj : q < j
    · have e2 := A_le hd (n := n + 1) (i := m) (i' := p) (j := j) (j' := q) (by omega) (by omega)
        (by omega) hq1 (by omega) hj2
      have e3 := A_le hd (n := n + 1) (i := m) (i' := p + 1) (j := j) (j' := q) (by omega)
        (by omega) (by omega) hq1 (by omega) hj2
      have := A_bounds (n + 1) d p q
      have := A_bounds (n + 1) d (p + 1) q
      simp [hpm, hqj]; omega
    · simp [hpm, hqj]

theorem entry_high {n : Nat} {d d' : List Bool} {j : Int} (hdel : IsDel n d d' 1 j)
    (hj : A (n + 1) d (n + 1) j = -1) {p q : Int} (hp1 : 1 ≤ p) (hp2 : p ≤ n) (hq1 : 1 ≤ q)
    (hq2 : q ≤ n) : A n d' p q = A (n + 1) d (p + 1) q := by
  have hd := hdel.mem
  rw [hdel.entry p q hp1 hp2 hq1 hq2]
  have hj1 := hdel.j1
  by_cases hqj : q < j
  · simp [hqj, show ¬ p < 1 by omega]
  · have e2 := A_le hd (n := n + 1) (i := p + 1) (i' := n + 1) (j := q) (j' := j) (by omega)
      (by omega) le_rfl hj1 (by omega) (by omega)
    have e3 := A_le hd (n := n + 1) (i := p + 1) (i' := n + 1) (j := q + 1) (j' := j) (by omega)
      (by omega) le_rfl hj1 (by omega) (by omega)
    have := A_bounds (n + 1) d (p + 1) q
    have := A_bounds (n + 1) d (p + 1) (q + 1)
    simp [hqj, show ¬ p < 1 by omega]; omega

/-- Deleting the top row and an arbitrary column: `A' ≥` the matrix shifted left. -/
theorem entry_duck {n : Nat} {d d' : List Bool} {j : Int} (hdel : IsDel n d d' (n + 1) j)
    {p q : Int} (hp1 : 1 ≤ p) (hp2 : p ≤ n) (hq1 : 1 ≤ q) (hq2 : q ≤ n) :
    A (n + 1) d p (q + 1) ≤ A n d' p q := by
  have hd := hdel.mem
  rw [hdel.entry p q hp1 hp2 hq1 hq2]
  by_cases hqj : q < j
  · simp only [hqj, if_true, show p < (n : Int) + 1 by omega]
    exact A_le hd hp1 le_rfl (by omega) hq1 (by omega) (by omega)
  · simp only [hqj, if_false, show p < (n : Int) + 1 by omega, if_true]; exact le_rfl

theorem entry_top {n : Nat} {d d' : List Bool} {j : Int} (hdel : IsDel n d d' (n + 1) j)
    (hj : A (n + 1) d (n + 1) j = -1) {p q : Int} (hp1 : 1 ≤ p) (hp2 : p ≤ n) (hq1 : 1 ≤ q)
    (hq2 : q ≤ n) : A n d' p q = A (n + 1) d p q := by
  have hd := hdel.mem
  rw [hdel.entry p q hp1 hp2 hq1 hq2]
  have hj1 := hdel.j1
  by_cases hqj : q < j
  · simp [hqj, show p < (n : Int) + 1 by omega]
  · have e2 := A_le hd (n := n + 1) (i := p) (i' := n + 1) (j := q) (j' := j) hp1
      (by omega) le_rfl hj1 (by omega) (by omega)
    have e3 := A_le hd (n := n + 1) (i := p) (i' := n + 1) (j := q + 1) (j' := j) hp1
      (by omega) le_rfl hj1 (by omega) (by omega)
    have := A_bounds (n + 1) d p q
    have := A_bounds (n + 1) d p (q + 1)
    simp [hqj, show p < (n : Int) + 1 by omega]; omega


/-! ## Payoffs -/

theorem payD_E {n : Nat} {d d' : List Bool} {i j h : Int}
    (hpar : ((n : Int) + 1 + (h - 1)) % 2 = 0)
    (hA : A (n + 1) d i j = 1 ∨ A (n + 1) d i j = -1)
    (h1 : A (n + 1) d i j = 1 → h ≤ H n d') (h2 : A (n + 1) d i j = -1 → h + 1 ≤ H n d') :
    G (n + 1) h ≤ payD n d d' i j := by
  unfold payD G F
  rcases hA with hA | hA
  · have := h1 hA
    simp only [hA, if_true]; push_cast; omega
  · have := h2 hA
    simp only [hA, show ¬ ((-1 : Int) = 1) by omega, if_false]; push_cast; omega

theorem payD_W {n : Nat} {d d' : List Bool} {i j h : Int}
    (hpar : ((n : Int) + 1 + h) % 2 = 0)
    (hA : A (n + 1) d i j = 1 ∨ A (n + 1) d i j = -1)
    (h1 : A (n + 1) d i j = 1 → h - 1 ≤ H n d') (h2 : A (n + 1) d i j = -1 → h ≤ H n d') :
    F (n + 1) h ≤ payD n d d' i j := by
  unfold payD F
  rcases hA with hA | hA
  · have := h1 hA
    simp only [hA, if_true]; push_cast; omega
  · have := h2 hA
    simp only [hA, show ¬ ((-1 : Int) = 1) by omega, if_false]; push_cast; omega

theorem H_ge_Hlo {n : Nat} {d : List Bool} (hd : d ∈ deals n) : Hlo n d ≤ H n d :=
  H_ge_of hd (by omega) (Hlo_le_Hhi hd).1 (Or.inl le_rfl)

theorem isum_col_to_diag (F : Int → Int → Int) (k b : Int) :
    isum 1 b (fun j => F (j - k) j) = isum (1 - k) (b - k) (fun p => F p (p + k)) := by
  rw [show 1 - k = 1 + -k by ring, show b - k = b + -k by ring, isum_shift]
  apply isum_congr
  intro i _ _
  show F (i - k) i = F (i + -k) (i + -k + k)
  congr 1 <;> ring

/-! ## Cheapest-taking deletion: diagonal sums -/

theorem sum_cheap_ge {n : Nat} {d d' : List Bool} {m j : Int} (hdel : IsDel n d d' m j)
    (hm : A (n + 1) d m j = 1) (hlow : ∀ p, 1 ≤ p → p < m → A (n + 1) d p j = -1)
    {a b c : Int} (ha : 1 ≤ a) (hac : 1 ≤ a + c) (hab : a ≤ b + 1) (hb : b ≤ n) (hbc : b + c ≤ n) :
    (isum a b fun p => A (n + 1) d p (p + c)) + A (n + 1) d (b + 1) (b + 1 + c) - 1 ≤
      isum a b fun p => A n d' p (p + c) := by
  have e : (isum a b fun p => A n d' p (p + c)) =
      isum a b (fun p => if p < max m (j - c) then A (n + 1) d p (p + c)
        else A (n + 1) d (p + 1) (p + 1 + c)) := by
    apply isum_congr
    intro i h1 h2
    rw [entry_cheap hdel hm hlow (by omega) (by omega) (by omega) (by omega)]
    by_cases hh : i < m ∨ i + c < j
    · rw [if_pos hh, if_pos (by omega)]
    · rw [if_neg hh, if_neg (by omega)]
      congr 1; ring
  rw [e]
  exact isum_step_ge (fun p => A (n + 1) d p (p + c)) (fun x => A_le_one _ _ _ _) _ a b hab

/-- `T'_k ≥ T_k − 1` after deleting the cheapest winner of the card `j`. -/
theorem T_cheap_ge {n : Nat} {d d' : List Bool} {m j : Int} (hdel : IsDel n d d' m j)
    (hm : A (n + 1) d m j = 1) (hlow : ∀ p, 1 ≤ p → p < m → A (n + 1) d p j = -1)
    {k : Int} (hk1 : -(n : Int) < k) (hk2 : k < n) : T (n + 1) d k - 1 ≤ T n d' k := by
  by_cases hk : 0 ≤ k
  · rw [T_nonneg_isum hk hk2, T_nonneg_isum (n := n + 1) hk (by omega)]
    have := sum_cheap_ge hdel hm hlow (a := 1) (b := n - k) (c := k) le_rfl (by omega) (by omega)
      (by omega) (by omega)
    rw [show ((n + 1 : Nat) : Int) - k = (n - k) + 1 by push_cast; ring, isum_succ (by omega)]
    omega
  · rw [T_nonpos_isum (by omega) hk1, T_nonpos_isum (n := n + 1) (by omega) (by omega)]
    have e1 : isum 1 ((n + 1 : Nat) + k) (fun j => A (n + 1) d (j - k) j) =
        isum (1 - k) (((n + 1 : Nat) : Int) + k - k) (fun p => A (n + 1) d p (p + k)) :=
      isum_col_to_diag (fun p q => A (n + 1) d p q) k _
    have e2 : isum 1 (n + k) (fun j => A n d' (j - k) j) =
        isum (1 - k) ((n : Int) + k - k) (fun p => A n d' p (p + k)) :=
      isum_col_to_diag (fun p q => A n d' p q) k _
    rw [e1, e2]
    have := sum_cheap_ge hdel hm hlow (a := 1 - k) (b := n) (c := k) (by omega) (by omega)
      (by omega) le_rfl (by omega)
    rw [show ((n + 1 : Nat) : Int) + k - k = (n : Int) + 1 by push_cast; ring,
      show (n : Int) + k - k = n by ring, isum_succ (by omega)]
    omega


/-- `A' n n = −1` whenever `A_{N,N} = −1` and the deleted column is not the last. -/
theorem east_ace_del {n : Nat} {d d' : List Bool} {i j : Int} (hdel : IsDel n d d' i j)
    (hace : A (n + 1) d (n + 1) (n + 1) = -1) (hj : j ≤ n) (hn : 1 ≤ n) : A n d' n n = -1 := by
  have hd := hdel.mem
  rw [hdel.entry n n (by omega) le_rfl (by omega) le_rfl]
  simp only [show ¬ (n : Int) < j by omega, if_false]
  have := A_le hd (n := n + 1) (i := if (n : Int) < i then n else n + 1) (i' := n + 1)
    (j := n + 1) (j' := n + 1) (by split_ifs <;> omega) (by split_ifs <;> omega) le_rfl
    (by omega) le_rfl le_rfl
  have := A_bounds (n + 1) d (if (n : Int) < i then n else n + 1) (n + 1)
  omega

/-! ## IV(E): the lead was a card that West can beat; West takes as cheaply as possible -/

theorem IVE_take {n : Nat} {d d' : List Bool} {m j l : Int} (hdel : IsDel n d d' m j)
    (hm : A (n + 1) d m j = 1) (hlow : ∀ p, 1 ≤ p → p < m → A (n + 1) d p j = -1)
    (hj : j ≤ n) (hl1 : -1 ≤ l) (hl2 : l + 5 ≤ ((n + 1 : Nat) : Int))
    (hace : A (n + 1) d (n + 1) (n + 1) = -1) (hTl : 0 < T (n + 1) d l)
    (hE2 : 0 ≤ isum 2 (((n + 1 : Nat) : Int) - 1 - (l + 1)) fun i => A (n + 1) d i (i + (l + 1)))
    (hE3 : ∃ k, 0 < S1 (n + 1) d l k ∧ 0 < S2 (n + 1) d l k)
    (hpar : (((n + 1 : Nat) : Int) + l) % 2 = 0) : l + 1 ≤ H n d' := by
  have hd := hdel.mem
  have hd' := hdel.mem'
  have hn : 3 ≤ n := by omega
  have hTe := T_parity hd (k := l) (by omega) (by omega)
  have hT1 := T_cheap_ge hdel hm hlow (k := l) (by omega) (by omega)
  have hlo' : l ≤ Hlo n d' := le_Hlo_of_T_nonneg hd' (by omega) (by omega) (by omega)
  have hhi' : l < Hhi n d' := Hhi_gt_of_T_pos hd' (by omega) (by omega) (by omega)
  apply H_ge_of hd' (by omega) (by omega)
  by_cases hc : l + 1 ≤ Hlo n d'
  · exact Or.inl hc
  right; left
  have hlo'' : Hlo n d' = l := by omega
  have hhi'' : Hhi n d' = l + 1 := by have := Hlo_le_Hhi hd'; omega
  have hE1 : condE1 n d' = true := by simp only [condE1, decide_eq_true_eq]; omega
  refine ⟨(eastAce_iff hd' (by omega)).2 (east_ace_del hdel hace hj (by omega)), hE1, ?_, ?_⟩
  · simp only [condE2, decide_eq_true_eq, hhi'']
    have hs := sum_cheap_ge hdel hm hlow (a := 2) (b := n - 1 - (l + 1)) (c := l + 1) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have hp := isum_parity (lo := 2) (hi := ((n + 1 : Nat) : Int) - 1 - (l + 1))
      (f := fun i => A (n + 1) d i (i + (l + 1))) (by omega) (by
        intro i h1 h2
        exact A_pm hd (by omega) (by omega) (by omega) (by omega))
    rw [show ((n + 1 : Nat) : Int) - 1 - (l + 1) = ((n : Int) - 1 - (l + 1)) + 1 by push_cast; ring,
      isum_succ (by omega)] at hE2 hp
    rw [show (n : Int) - 1 - (l + 1) + 1 + 1 - 2 = (n : Int) - 1 - (l + 1) + 1 + 1 - 2 from rfl] at hp
    omega
  · rw [condE3_iff hE1, hlo'', hhi'']
    obtain ⟨k, hk1, hk2, hS1, hS2, hA⟩ := lemma92 hd hl1 hpar hE3
    refine ⟨k, ?_, ?_⟩
    · have hs := sum_cheap_ge hdel hm hlow (a := 2) (b := 2 * k) (c := l) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have := A_le hd (n := n + 1) (i := 2 * k + 1) (i' := 2 * k + 1) (j := 2 * k + 1 + (l + 1))
        (j' := 2 * k + 1 + l) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
      unfold S1 at hS1
      omega
    · have hs := sum_cheap_ge hdel hm hlow (a := 2 * k + 1) (b := n - (l + 1) - 1) (c := l + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      unfold S2 at hS2
      rw [show ((n + 1 : Nat) : Int) - (l + 1) - 1 = ((n : Int) - (l + 1) - 1) + 1 by push_cast; ring,
        isum_succ (by omega)] at hS2
      omega


/-- The cheapest card of West that beats East's `j`-th card. -/
theorem exists_cheapest {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1)) {j : Int}
    (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) (h : A (n + 1) d (n + 1) j = 1) :
    ∃ m : Int, 1 ≤ m ∧ m ≤ n + 1 ∧ A (n + 1) d m j = 1 ∧
      ∀ p, 1 ≤ p → p < m → A (n + 1) d p j = -1 := by
  classical
  have hex : ∃ t : Nat, A (n + 1) d ((t : Int) + 1) j = 1 := ⟨n, by push_cast; exact h⟩
  refine ⟨(Nat.find hex : Int) + 1, by omega, ?_, Nat.find_spec hex, ?_⟩
  · have := Nat.find_min' hex (m := n) (by push_cast; exact h)
    omega
  · intro p hp1 hp2
    have := Nat.find_min hex (m := (p - 1).toNat) (by omega)
    rw [show (((p - 1).toNat : Nat) : Int) + 1 = p by omega] at this
    have hfn := Nat.find_min' hex (m := n) (by push_cast; exact h)
    exact (A_pm hd hp1 (by omega) hj1 hj2).resolve_left this

theorem IVE_high {n : Nat} {d d' : List Bool} {j l : Int} (hdel : IsDel n d d' 1 j)
    (hj : A (n + 1) d (n + 1) j = -1) (hl1 : -1 ≤ l) (hl2 : l + 5 ≤ ((n + 1 : Nat) : Int))
    (hE2 : 0 ≤ isum 2 (((n + 1 : Nat) : Int) - 1 - (l + 1)) fun i => A (n + 1) d i (i + (l + 1))) :
    l + 2 ≤ H n d' := by
  have hd' := hdel.mem'
  have hT : T n d' (l + 2) = isum 2 (((n + 1 : Nat) : Int) - 1 - (l + 1))
      fun i => A (n + 1) d i (i + (l + 1)) := by
    rw [T_nonneg_isum (by omega) (by omega)]
    have e : isum 2 ((n : Int) - (l + 2) + 1) (fun p => A (n + 1) d p (p + (l + 1))) =
        isum 1 ((n : Int) - (l + 2)) (fun i => A (n + 1) d (i + 1) (i + 1 + (l + 1))) :=
      isum_shift 1 ((n : Int) - (l + 2)) 1 (fun p => A (n + 1) d p (p + (l + 1)))
    rw [show ((n + 1 : Nat) : Int) - 1 - (l + 1) = (n : Int) - (l + 2) + 1 by push_cast; ring, e]
    apply isum_congr
    intro i h1 h2
    rw [entry_high hdel hj (by omega) (by omega) (by omega) (by omega)]
    congr 1; ring
  have := le_Hlo_of_T_nonneg hd' (k := l + 2) (by omega) (by omega) (by omega)
  have := H_ge_Hlo hd'
  omega


/-! ## IV(W): West leads his highest card -/

theorem T_duck_nonneg {n : Nat} {d d' : List Bool} {j : Int} (hdel : IsDel n d d' (n + 1) j)
    {k : Int} (hk : 0 ≤ k) (hkn : k < n) :
    (isum 1 (n - k) fun p => A (n + 1) d p (p + (k + 1))) ≤ T n d' k := by
  rw [T_nonneg_isum hk hkn]
  apply isum_mono
  intro i h1 h2
  have := entry_duck hdel (p := i) (q := i + k) (by omega) (by omega) (by omega) (by omega)
  rw [show i + (k + 1) = i + k + 1 by ring]
  exact this

theorem T_duck_neg {n : Nat} {d d' : List Bool} {j : Int} (hdel : IsDel n d d' (n + 1) j)
    (hn : 2 ≤ n) : (isum 2 n fun p => A (n + 1) d p p) ≤ T n d' (-1) := by
  rw [T_nonpos_isum (by omega) (by omega)]
  have e : isum 1 ((n : Int) + -1) (fun j => A n d' (j - -1) j) =
      isum (1 - -1) ((n : Int) + -1 - -1) (fun p => A n d' p (p + -1)) :=
    isum_col_to_diag (fun p q => A n d' p q) (-1) _
  rw [e, show (1 : Int) - -1 = 2 by norm_num, show (n : Int) + -1 - -1 = n by ring]
  apply isum_mono
  intro i h1 h2
  have := entry_duck hdel (p := i) (q := i + -1) (by omega) (by omega) (by omega) (by omega)
  rw [show i + -1 + 1 = i by ring] at this
  exact this

theorem IVW_duck {n : Nat} {d d' : List Bool} {j l : Int} (hdel : IsDel n d d' (n + 1) j)
    (hj : A (n + 1) d (n + 1) j = 1) (hl1 : -1 ≤ l) (hl2 : l + 5 ≤ ((n + 1 : Nat) : Int))
    (hace : A (n + 1) d (n + 1) (n + 1) = -1) (hTl : 0 < T (n + 1) d l)
    (hE2 : 0 ≤ isum 2 (((n + 1 : Nat) : Int) - 1 - (l + 1)) fun i => A (n + 1) d i (i + (l + 1)))
    (hE3 : ∃ k, 0 < S1 (n + 1) d l k ∧ 0 < S2 (n + 1) d l k)
    (hpar : (((n + 1 : Nat) : Int) + (l + 1)) % 2 = 0) : l ≤ H n d' := by
  have hd := hdel.mem
  have hd' := hdel.mem'
  have hn : 3 ≤ n := by omega
  have hHlo := H_ge_Hlo hd'
  have hjn : j ≤ n := by
    by_contra hc'
    have := hdel.j2
    have : j = n + 1 := by omega
    rw [this] at hj; omega
  by_cases hl0 : l = -1
  · have h1 := T_duck_neg hdel (by omega)
    have h2 : 0 ≤ isum 2 n fun p => A (n + 1) d p p := by
      rw [show ((n + 1 : Nat) : Int) - 1 - (l + 1) = n by push_cast; omega] at hE2
      refine le_trans hE2 (le_of_eq (isum_congr ?_))
      intro i _ _
      congr 1; omega
    have := le_Hlo_of_T_nonneg hd' (k := -1) (by omega) (by omega) (by omega)
    omega
  · have hTe := T_parity hd (k := l) (by omega) (by omega)
    have hT' : 0 < T n d' (l - 1) := by
      by_cases hl00 : l = 0
      · have h1 := T_duck_neg hdel (by omega)
        have e0 : T (n + 1) d l = isum 1 ((n : Int) + 1) fun p => A (n + 1) d p (p + l) := by
          rw [T_nonneg_isum (by omega) (by omega),
            show ((n + 1 : Nat) : Int) - l = n + 1 by push_cast; omega]
        rw [e0, isum_peel (by omega), isum_succ (by omega)] at hTl hTe
        have e2 : (isum (1 + 1) (n : Int) fun p => A (n + 1) d p (p + l)) =
            isum 2 (n : Int) fun p => A (n + 1) d p (p + l) := rfl
        rw [e2] at hTl hTe
        have a1 := A_le_one (n + 1) d 1 (1 + l)
        have a2 : A (n + 1) d ((n : Int) + 1) ((n : Int) + 1 + l) = -1 := by
          rw [show (n : Int) + 1 + l = n + 1 by omega]; exact hace
        have : (isum 2 n fun p => A (n + 1) d p (p + l)) = isum 2 n fun p => A (n + 1) d p p := by
          apply isum_congr; intro i _ _; congr 1; omega
        have e1 : (l - 1 : Int) = -1 := by omega
        rw [e1]
        omega
      · have h1 := T_duck_nonneg hdel (k := l - 1) (by omega) (by omega)
        have e0 : T (n + 1) d l = isum 1 ((n : Int) - (l - 1)) fun p => A (n + 1) d p (p + (l - 1 + 1)) := by
          rw [T_nonneg_isum (by omega) (by omega), show ((n + 1 : Nat) : Int) - l = n - (l - 1) by push_cast; ring]
          apply isum_congr; intro i _ _; congr 1; ring
        omega
    have hlo' : l - 1 ≤ Hlo n d' := le_Hlo_of_T_nonneg hd' (by omega) (by omega) hT'.le
    have hhi' : l - 1 < Hhi n d' := Hhi_gt_of_T_pos hd' (by omega) (by omega) hT'
    apply H_ge_of hd' (by omega) (by omega)
    by_cases hc : l ≤ Hlo n d'
    · exact Or.inl hc
    right; left
    have hlo'' : Hlo n d' = l - 1 := by omega
    have hhi'' : Hhi n d' = l := by have := Hlo_le_Hhi hd'; omega
    have hE1 : condE1 n d' = true := by simp only [condE1, decide_eq_true_eq]; omega
    obtain ⟨k, hk1, hk2⟩ := hE3
    have hkb : 2 * k + 1 ≤ ((n + 1 : Nat) : Int) - (l + 1) - 1 := by
      by_contra hc'; unfold S2 at hk2; rw [isum_of_lt (by omega)] at hk2; omega
    have hk0 : 1 ≤ k := by
      by_contra hc'; unfold S1 at hk1; rw [isum_of_lt (by omega)] at hk1; omega
    refine ⟨(eastAce_iff hd' (by omega)).2 (east_ace_del hdel hace hjn (by omega)), hE1, ?_, ?_⟩
    · simp only [condE2, decide_eq_true_eq, hhi'']
      refine le_trans ?_ (isum_mono (f := fun i => A (n + 1) d i (i + (l + 1))) ?_)
      · rw [show ((n + 1 : Nat) : Int) - 1 - (l + 1) = (n : Int) - 1 - l by push_cast; ring] at hE2
        exact hE2
      · intro i h1 h2
        have := entry_duck hdel (p := i) (q := i + l) (by omega) (by omega) (by omega) (by omega)
        rw [show i + (l + 1) = i + l + 1 by ring]
        exact this
    · rw [condE3_iff hE1, hlo'', hhi'']
      refine ⟨k, ?_, ?_⟩
      · unfold S1 at hk1
        refine lt_of_lt_of_le hk1 (isum_mono ?_)
        intro i h1 h2
        have := entry_duck hdel (p := i) (q := i + (l - 1)) (by omega) (by omega) (by omega)
          (by omega)
        rw [show i + (l - 1) + 1 = i + l by ring] at this
        exact this
      · unfold S2 at hk2
        rw [show ((n + 1 : Nat) : Int) - (l + 1) - 1 = (n : Int) - l - 1 by push_cast; ring] at hk2
        refine lt_of_lt_of_le hk2 (isum_mono ?_)
        intro i h1 h2
        have := entry_duck hdel (p := i) (q := i + l) (by omega) (by omega) (by omega) (by omega)
        rw [show i + (l + 1) = i + l + 1 by ring]
        exact this


/-- Runs along the diagonals `A_{i,i}` and `A_{i+1,i}`: from a `+1` on the diagonal, either the
diagonal stays `+1` or the difference of the two sums drops. -/
theorem comb_diag {N : Nat} {d : List Bool} (hd : d ∈ deals N) {a : Int} (ha : 1 ≤ a)
    (hD : A N d a a = 1) : ∀ t : Nat, a + t ≤ N →
    ((isum a (a + t) (fun i => A N d i i) = t + 1 ∧
        isum a (a + t - 1) (fun i => A N d (i + 1) i) = t ∧ A N d (a + t) (a + t) = 1) ∨
      isum a (a + t) (fun i => A N d i i) - isum a (a + t - 1) (fun i => A N d (i + 1) i) ≤ -1)
  | 0 => by
    intro _
    left
    simp only [Nat.cast_zero, add_zero]
    refine ⟨?_, ?_, hD⟩
    · rw [isum_peel le_rfl, isum_of_lt (by omega)]; simp [hD]
    · rw [isum_of_lt (by omega)]
  | t + 1 => by
    intro hb
    have ih := comb_diag hd ha hD t (by push_cast at hb; omega)
    have e1 : a + ((t + 1 : Nat) : Int) = (a + t) + 1 := by push_cast; ring
    have eZ : (isum a (a + t) fun i => A N d (i + 1) i) =
        (isum a (a + t - 1) fun i => A N d (i + 1) i) + A N d (a + t + 1) (a + t) := by
      have := isum_succ (lo := a) (hi := a + t - 1) (by omega) (fun i => A N d (i + 1) i)
      rw [show a + t - 1 + 1 = a + t by ring] at this
      rw [this]
    rw [e1, show (a + t + 1 - 1 : Int) = a + t by ring, isum_succ (by omega), eZ]
    have hle := A_le hd (n := N) (i := a + t + 1) (i' := a + t + 1) (j := a + t + 1) (j' := a + t)
      (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
    have hpm := A_pm hd (i := a + t + 1) (j := a + t + 1) (by omega) (by omega) (by omega)
      (by omega)
    rcases ih with ⟨h1, h2, h3⟩ | h
    · have hz := A_le hd (n := N) (i := a + t) (i' := a + t + 1) (j := a + t) (j' := a + t)
        (by omega) (by omega) (by omega) (by omega) le_rfl (by omega)
      have hz' := A_le_one N d (a + t + 1) (a + t)
      rcases hpm with hp | hp
      · left
        refine ⟨?_, ?_, hp⟩
        · rw [h1]; push_cast; omega
        · rw [h2]; push_cast; omega
      · right
        push_cast at *
        omega
    · right
      omega

theorem comb_false {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1)) {m : Int} (hm : 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ n) (hW : A (n + 1) d n n = 1)
    (hE2 : 0 ≤ isum 2 n fun i => A (n + 1) d i i)
    (hX : (isum 2 (2 * m) fun i => A (n + 1) d i i) < 0)
    (hY : (isum (2 * m + 1) (n - 2) fun i => A (n + 1) d (i + 1) i) < 0) : False := by
  have e0 : (isum 2 n fun i => A (n + 1) d i i) =
      (isum 2 (2 * m) fun i => A (n + 1) d i i) + isum (2 * m + 1) n fun i => A (n + 1) d i i :=
    isum_split (m := 2 * m) (by omega) (by omega) _
  have eS : (isum (2 * m + 1) n fun i => A (n + 1) d i i) =
      (isum (2 * m + 1) (n - 1) fun i => A (n + 1) d i i) + A (n + 1) d n n := by
    have := isum_succ (lo := 2 * m + 1) (hi := (n : Int) - 1) (by omega) (fun i => A (n + 1) d i i)
    rw [show (n : Int) - 1 + 1 = n by ring] at this
    exact this
  have eD : (isum (2 * m + 1) (n - 1) fun i => A (n + 1) d i i) =
      A (n + 1) d (2 * m + 1) (2 * m + 1) +
        isum (2 * m + 1 + 1) (n - 1) fun i => A (n + 1) d i i :=
    isum_peel (by omega) _
  have eSh : (isum (2 * m + 1 + 1) (n - 1) fun i => A (n + 1) d i i) =
      isum (2 * m + 1) (n - 2) fun i => A (n + 1) d (i + 1) (i + 1) := by
    have := isum_shift (2 * m + 1) ((n : Int) - 2) 1 (fun i => A (n + 1) d i i)
    rw [show (n : Int) - 2 + 1 = n - 1 by ring] at this
    exact this
  have hmono : (isum (2 * m + 1) (n - 2) fun i => A (n + 1) d (i + 1) (i + 1)) ≤
      isum (2 * m + 1) (n - 2) fun i => A (n + 1) d (i + 1) i := by
    apply isum_mono
    intro i h1 h2
    exact A_le hd (n := n + 1) (i := i + 1) (i' := i + 1) (j := i + 1) (j' := i) (by omega) le_rfl
      (by omega) (by omega) (by omega) (by omega)
  have hDa : A (n + 1) d (2 * m + 1) (2 * m + 1) = 1 := by
    have := A_le_one (n + 1) d (2 * m + 1) (2 * m + 1)
    omega
  have key := comb_diag hd (a := 2 * m + 1) (by omega) hDa ((n - 1 - (2 * m + 1)).toNat)
    (by omega)
  rw [show (2 * m + 1) + (((n : Int) - 1 - (2 * m + 1)).toNat : Int) = (n : Int) - 1 by omega,
    show (n : Int) - 1 - 1 = n - 2 by ring] at key
  rcases key with ⟨k1, k2, k3⟩ | k
  · have : (((n : Int) - 1 - (2 * m + 1)).toNat : Int) = n - 1 - (2 * m + 1) := by omega
    omega
  · omega


theorem W3_false {n : Nat} {d d' : List Bool} {j : Int} (hdel : IsDel n d d' (n + 1) j)
    (hj : A (n + 1) d (n + 1) j = -1) (hW : A (n + 1) d n n = 1)
    (hE2 : 0 ≤ isum 2 n fun i => A (n + 1) d i i) (hW1 : condW1 n d' = true)
    (hlo : Hlo n d' = -1) (hhi : Hhi n d' = 0) : condW3 n d' = false := by
  by_contra hc
  have hc' : condW3 n d' = true := by simpa using hc
  obtain ⟨m, h1, h2⟩ := (condW3_iff hW1).1 hc'
  rw [hhi] at h1
  rw [hlo, show (n : Int) + -1 - 1 = n - 2 by ring] at h2
  have hm2 : 2 * m + 3 ≤ n := by
    by_contra hh; rw [isum_of_lt (by omega)] at h2; omega
  have hm : 1 ≤ m := by
    by_contra hh; rw [isum_of_lt (by omega)] at h1; omega
  refine comb_false hdel.mem hm hm2 hW hE2 ?_ ?_
  · refine lt_of_le_of_lt (le_of_eq (isum_congr ?_)) h1
    intro i hi1 hi2
    rw [entry_top hdel hj (p := i - 0) (q := i) (by omega) (by omega) (by omega) (by omega)]
    simp
  · refine lt_of_le_of_lt (le_of_eq (isum_congr ?_)) h2
    intro i hi1 hi2
    rw [entry_top hdel hj (p := i - -1) (q := i) (by omega) (by omega) (by omega) (by omega)]
    congr 1


theorem IVW_top {n : Nat} {d d' : List Bool} {j l : Int} (hdel : IsDel n d d' (n + 1) j)
    (hj : A (n + 1) d (n + 1) j = -1) (hl1 : -1 ≤ l) (hl2 : l + 5 ≤ ((n + 1 : Nat) : Int))
    (hace : A (n + 1) d (n + 1) (n + 1) = -1) (hTl : 0 < T (n + 1) d l)
    (hE2 : 0 ≤ isum 2 (((n + 1 : Nat) : Int) - 1 - (l + 1)) fun i => A (n + 1) d i (i + (l + 1)))
    (hE3 : ∃ k, 0 < S1 (n + 1) d l k ∧ 0 < S2 (n + 1) d l k) : l + 1 ≤ H n d' := by
  have hd := hdel.mem
  have hd' := hdel.mem'
  have hn : 3 ≤ n := by omega
  have hHlo := H_ge_Hlo hd'
  obtain ⟨k, hk1, hk2⟩ := hE3
  have hkb : 2 * k + 1 ≤ ((n + 1 : Nat) : Int) - (l + 1) - 1 := by
    by_contra hc'; unfold S2 at hk2; rw [isum_of_lt (by omega)] at hk2; omega
  have hk0 : 1 ≤ k := by
    by_contra hc'; unfold S1 at hk1; rw [isum_of_lt (by omega)] at hk1; omega
  unfold S1 at hk1
  unfold S2 at hk2
  rw [show ((n + 1 : Nat) : Int) - (l + 1) - 1 = (n : Int) - (l + 1) by push_cast; ring] at hk2
  rw [show ((n + 1 : Nat) : Int) - 1 - (l + 1) = (n : Int) - (l + 1) by push_cast; ring] at hE2
  have hT' : 0 < T n d' l := by
    by_cases hl0 : l = -1
    · have e : isum 1 ((n : Int) + -1) (fun j => A n d' (j - -1) j) =
          isum (1 - -1) ((n : Int) + -1 - -1) (fun p => A n d' p (p + -1)) :=
        isum_col_to_diag (fun p q => A n d' p q) (-1) _
      rw [hl0, T_nonpos_isum (by omega) (by omega), e,
        show (1 : Int) - -1 = 2 by norm_num, show (n : Int) + -1 - -1 = n by ring,
        isum_split (m := 2 * k) (by omega) (by omega)]
      have c1 : (isum 2 (2 * k) fun p => A n d' p (p + -1)) =
          isum 2 (2 * k) fun i => A (n + 1) d i (i + l) := by
        apply isum_congr; intro i hi1 hi2
        rw [entry_top hdel hj (by omega) (by omega) (by omega) (by omega)]; congr 1; omega
      have c2 : (isum (2 * k + 1) n fun i => A (n + 1) d i (i + (l + 1))) ≤
          isum (2 * k + 1) n fun p => A n d' p (p + -1) := by
        apply isum_mono; intro i hi1 hi2
        rw [entry_top hdel hj (by omega) (by omega) (by omega) (by omega)]
        have := A_le hd (n := n + 1) (i := i) (i' := i) (j := i + (l + 1)) (j' := i + -1)
          (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
        exact this
      rw [show (n : Int) - (l + 1) = n by omega] at hk2
      omega
    · have e1 : T n d' l = isum 1 (n - l) (fun p => A (n + 1) d p (p + l)) := by
        rw [T_nonneg_isum (by omega) (by omega)]
        apply isum_congr; intro i hi1 hi2
        exact entry_top hdel hj (by omega) (by omega) (by omega) (by omega)
      have e2 : T (n + 1) d l = isum 1 (n - l) (fun p => A (n + 1) d p (p + l)) +
          A (n + 1) d (n - l + 1) (n - l + 1 + l) := by
        rw [T_nonneg_isum (by omega) (by omega),
          show ((n + 1 : Nat) : Int) - l = (n - l) + 1 by push_cast; ring, isum_succ (by omega)]
      have a1 : A (n + 1) d (n - l + 1) (n - l + 1 + l) = -1 := by
        rw [show (n : Int) - l + 1 + l = n + 1 by ring]
        have := A_le hd (n := n + 1) (i := n - l + 1) (i' := n + 1) (j := n + 1) (j' := n + 1)
          (by omega) (by omega) le_rfl (by omega) le_rfl le_rfl
        have := A_bounds (n + 1) d (n - l + 1) (n + 1)
        omega
      omega
  have hlo' : l ≤ Hlo n d' := le_Hlo_of_T_nonneg hd' (by omega) (by omega) hT'.le
  have hhi' : l < Hhi n d' := Hhi_gt_of_T_pos hd' (by omega) (by omega) hT'
  apply H_ge_of hd' (by omega) (by omega)
  by_cases hc : l + 1 ≤ Hlo n d'
  · exact Or.inl hc
  right
  have hlo'' : Hlo n d' = l := by omega
  have hhi'' : Hhi n d' = l + 1 := by have := Hlo_le_Hhi hd'; omega
  have hD := entry_top hdel hj (p := n) (q := n) (by omega) le_rfl (by omega) le_rfl
  have hE1 : condE1 n d' = true := by simp only [condE1, decide_eq_true_eq]; omega
  have hb : A (n + 1) d ((n : Int) - (l + 1)) n ≤ A (n + 1) d n n :=
    A_le hd (n := n + 1) (i := n - (l + 1)) (i' := n) (j := n) (j' := n) (by omega) (by omega)
      (by omega) (by omega) le_rfl (by omega)
  have hpm := A_pm hd (i := n) (j := n) (by omega) (by omega) (by omega) (by omega)
  have hE3a : ∀ {lo hi c : Int}, 1 ≤ lo → hi ≤ n → 1 ≤ lo + c → hi + c ≤ n →
      (isum lo hi fun i => A n d' i (i + c)) = isum lo hi fun i => A (n + 1) d i (i + c) := by
    intro lo hi c h1 h2 h3 h4
    apply isum_congr; intro i hi1 hi2
    exact entry_top hdel hj (by omega) (by omega) (by omega) (by omega)
  rcases hpm with hA | hA
  · -- West holds the highest remaining card
    right
    have hW : A n d' n n = 1 := by rw [hD]; exact hA
    have hef : eastAce n d' = false := by
      by_contra hcc
      have := (eastAce_iff hd' (by omega)).1 (by simpa using hcc)
      omega
    refine ⟨hef, ?_⟩
    by_cases hl1' : 1 ≤ l
    · left; simp only [condW1, decide_eq_false_iff_not]; omega
    by_cases hl0 : l = 0
    · right; left
      subst hl0
      simp only [condW2, decide_eq_false_iff_not, not_le, hlo'']
      have c : (isum 2 ((n : Int) - 1 + 0) fun i => A n d' (i - 0) i) =
          isum 2 ((n : Int) - 1) fun i => A (n + 1) d i i := by
        rw [show (n : Int) - 1 + 0 = n - 1 by ring]
        apply isum_congr; intro i hi1 hi2
        rw [entry_top hdel hj (p := i - 0) (q := i) (by omega) (by omega) (by omega) (by omega)]
        simp
      rw [c, isum_split (m := 2 * k) (by omega) (by omega)]
      have c2 : (isum (2 * k + 1) (n - (0 + 1)) fun i => A (n + 1) d i (i + (0 + 1))) ≤
          isum (2 * k + 1) (n - 1) fun i => A (n + 1) d i i := by
        rw [show (n : Int) - (0 + 1) = n - 1 by ring]
        apply isum_mono; intro i hi1 hi2
        exact A_le hd (n := n + 1) (i := i) (i' := i) (j := i + (0 + 1)) (j' := i)
          (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
      have c1 : (isum 2 (2 * k) fun i => A (n + 1) d i (i + 0)) =
          isum 2 (2 * k) fun i => A (n + 1) d i i := by
        apply isum_congr; intro i _ _; congr 1; ring
      omega
    · right; right
      have hl' : l = -1 := by omega
      subst hl'
      have hW1 : condW1 n d' = true := by simp only [condW1, decide_eq_true_eq]; omega
      refine W3_false hdel hj hA ?_ hW1 hlo'' (by omega)
      rw [show (n : Int) - (-1 + 1) = n by ring] at hE2
      refine le_trans hE2 (le_of_eq (isum_congr ?_))
      intro i _ _; congr 1; ring
  · -- East holds the highest remaining card
    left
    have hE : A n d' n n = -1 := by rw [hD]; exact hA
    refine ⟨(eastAce_iff hd' (by omega)).2 hE, hE1, ?_, ?_⟩
    · simp only [condE2, decide_eq_true_eq, hhi'']
      rw [hE3a (by omega) (by omega) (by omega) (by omega)]
      have sp := isum_succ (lo := 2) (hi := (n : Int) - 1 - (l + 1)) (by omega)
        (fun i => A (n + 1) d i (i + (l + 1)))
      rw [show (n : Int) - 1 - (l + 1) + 1 = n - (l + 1) by ring,
        show (n : Int) - (l + 1) + (l + 1) = n by ring] at sp
      omega
    · rw [condE3_iff hE1, hlo'', hhi'']
      refine ⟨k, ?_, ?_⟩
      · rw [hE3a (by omega) (by omega) (by omega) (by omega)]; exact hk1
      · rw [hE3a (by omega) (by omega) (by omega) (by omega)]
        have sp := isum_succ (lo := 2 * k + 1) (hi := (n : Int) - (l + 1) - 1) (by omega)
          (fun i => A (n + 1) d i (i + (l + 1)))
        rw [show (n : Int) - (l + 1) - 1 + 1 = n - (l + 1) by ring,
          show (n : Int) - (l + 1) + (l + 1) = n by ring] at sp
        omega

end CaseIV

open CaseIV in
theorem CaseIV_E {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1))
    (hne : Hlo (n + 1) d ≠ Hhi (n + 1) d) (hc : ClassIV (n + 1) d)
    (hpar : ((n : Int) + 1 + Hlo (n + 1) d) % 2 = 0) :
    SecondGe n d (G (n + 1) (Hhi (n + 1) d)) := by
  obtain ⟨l, hl, hh, hl1, hl2, hace, hTl, hE2, hE3⟩ := classIV_facts hd (by omega) hne hc
  rw [hh]
  rw [hl] at hpar
  push_cast at hace
  intro j hj1 hj2
  by_cases hj : A (n + 1) d (n + 1) j = -1
  · have hA := A_le hd (n := n + 1) (i := 1) (i' := n + 1) (j := j) (j' := j) le_rfl (by omega)
      le_rfl hj1 le_rfl hj2
    have hA1 : A (n + 1) d 1 j = -1 := by
      have := A_bounds (n + 1) d 1 j; omega
    refine ⟨1, le_rfl, by omega, fun d' hdel => ?_⟩
    exact payD_E (by omega) (Or.inr hA1) (fun h => by omega)
      (fun _ => by have := IVE_high hdel hj hl1 hl2 hE2; have := H_ge_Hlo hdel.mem'; omega)
  · have hA1 : A (n + 1) d (n + 1) j = 1 := (A_pm hd (by omega) le_rfl hj1 hj2).resolve_right hj
    obtain ⟨m, hm1, hm2, hm, hlow⟩ := exists_cheapest hd hj1 hj2 hA1
    refine ⟨m, hm1, hm2, fun d' hdel => ?_⟩
    have hjn : j ≤ n := by
      by_contra hc'
      have : j = n + 1 := by omega
      rw [this] at hA1; omega
    exact payD_E (by omega) (Or.inl hm) (fun _ => IVE_take hdel hm hlow hjn hl1 hl2 hace hTl hE2
      hE3 (by push_cast; omega)) (fun h => by omega)

open CaseIV in
theorem CaseIV_W {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1))
    (hne : Hlo (n + 1) d ≠ Hhi (n + 1) d) (hc : ClassIV (n + 1) d)
    (hpar : ((n : Int) + 1 + Hhi (n + 1) d) % 2 = 0) :
    LeadGe n d (F (n + 1) (Hhi (n + 1) d)) := by
  obtain ⟨l, hl, hh, hl1, hl2, hace, hTl, hE2, hE3⟩ := classIV_facts hd (by omega) hne hc
  rw [hh]
  rw [hh] at hpar
  push_cast at hace
  refine ⟨n + 1, by omega, le_rfl, fun j hj1 hj2 d' hdel => ?_⟩
  have hA := A_pm hd (i := n + 1) (j := j) (by omega) le_rfl hj1 hj2
  exact payD_W (by omega) hA
    (fun h => by have := IVW_duck hdel h hl1 hl2 hace hTl hE2 hE3 (by push_cast; omega); omega)
    (fun h => by have := IVW_top hdel h hl1 hl2 hace hTl hE2 hE3; omega)

end W91
end Whist
