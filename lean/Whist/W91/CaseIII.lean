import Whist.W91.Lib

/-!
# Theorem 9.1, Case III (Wästlund §9.3): West secures `H̄`

`CaseIII_W`: West on lead, `n + 1 ≡ H̄ (mod 2)`. `CaseIII_E`: East on lead, `n + 1 ≡ H̲ (mod 2)`.
In the other parities the `H̄` target equals the `H̲` one, which `P82` covers.
-/

namespace Whist
namespace W91
namespace CaseIII

/-! ## Finite sums -/

theorem sumFrom_le' {f g : Int → Int} : ∀ {lo : Int} {c : Nat},
    (∀ x, lo ≤ x → x < lo + c → f x ≤ g x) → sumFrom f lo c ≤ sumFrom g lo c
  | _, 0, _ => le_refl _
  | lo, c + 1, h => by
    simp only [sumFrom]
    have h1 := h lo le_rfl (by push_cast; omega)
    have h2 := sumFrom_le' (f := f) (g := g) (lo := lo + 1) (c := c)
      (fun x hx1 hx2 => h x (by omega) (by push_cast; omega))
    omega

theorem isum_mono {lo hi : Int} {f g : Int → Int} (h : ∀ i, lo ≤ i → i ≤ hi → f i ≤ g i) :
    isum lo hi f ≤ isum lo hi g := by
  unfold isum
  apply sumFrom_le'
  intro x h1 h2
  exact h x h1 (by omega)

theorem isum_congr {lo hi : Int} {f g : Int → Int} (h : ∀ i, lo ≤ i → i ≤ hi → f i = g i) :
    isum lo hi f = isum lo hi g := by
  unfold isum
  apply sumFrom_congr
  intro x h1 h2
  exact h x h1 (by omega)

theorem isum_single (x : Int) (f : Int → Int) : isum x x f = f x := by
  unfold isum
  rw [show (x + 1 - x).toNat = 1 by omega]
  exact sumFrom_one f x

theorem isum_cons {lo hi : Int} (f : Int → Int) (h : lo ≤ hi) :
    isum lo hi f = f lo + isum (lo + 1) hi f := by
  unfold isum
  rw [show (hi + 1 - lo).toNat = (hi + 1 - (lo + 1)).toNat + 1 by omega]
  rfl

theorem isum_split {lo m hi : Int} (f : Int → Int) (h1 : lo ≤ m + 1) (h2 : m ≤ hi) :
    isum lo hi f = isum lo m f + isum (m + 1) hi f := by
  unfold isum
  rw [show (hi + 1 - lo).toNat = (m + 1 - lo).toNat + (hi + 1 - (m + 1)).toNat by omega,
    sumFrom_add]
  congr 2
  omega

theorem isum_snoc {lo hi : Int} (f : Int → Int) (h : lo ≤ hi) :
    isum lo hi f = isum lo (hi - 1) f + f hi := by
  rw [isum_split f (m := hi - 1) (by omega) (by omega), show hi - 1 + 1 = hi by ring,
    isum_single]

theorem isum_shift {lo hi : Int} (f : Int → Int) (s : Int) :
    isum (lo + s) (hi + s) f = isum lo hi (fun i => f (i + s)) := by
  unfold isum
  rw [show hi + s + 1 - (lo + s) = hi + 1 - lo by ring]
  exact sumFrom_shift f s lo _

theorem isum_nonneg {lo hi : Int} {f : Int → Int} (h : ∀ i, lo ≤ i → i ≤ hi → 0 ≤ f i) :
    0 ≤ isum lo hi f := by
  have : isum lo hi (fun _ => 0) = 0 := by
    unfold isum
    exact sumFrom_eq_zero (fun _ _ _ => rfl)
  rw [← this]
  exact isum_mono h

theorem isum_le_one_of {lo hi : Int} {f : Int → Int} (h : ∀ i, lo ≤ i → i ≤ hi → f i = 1) :
    0 ≤ isum lo hi f := isum_nonneg (fun i h1 h2 => by rw [h i h1 h2]; omega)

theorem sumFrom_parity {f : Int → Int} : ∀ {lo : Int} {c : Nat},
    (∀ x, lo ≤ x → x < lo + c → f x = 1 ∨ f x = -1) → (sumFrom f lo c - c) % 2 = 0
  | _, 0, _ => by simp [sumFrom]
  | lo, c + 1, h => by
    simp only [sumFrom]
    have h1 := h lo le_rfl (by push_cast; omega)
    have h2 := sumFrom_parity (f := f) (lo := lo + 1) (c := c)
      (fun x hx1 hx2 => h x (by omega) (by push_cast; omega))
    push_cast
    omega

/-- A sum of `±1` terms has the parity of the number of terms. -/
theorem isum_parity {lo hi : Int} {f : Int → Int} (hlo : lo ≤ hi + 1)
    (h : ∀ i, lo ≤ i → i ≤ hi → f i = 1 ∨ f i = -1) : (isum lo hi f - (hi + 1 - lo)) % 2 = 0 := by
  unfold isum
  have := sumFrom_parity (f := f) (lo := lo) (c := (hi + 1 - lo).toNat)
    (fun x h1 h2 => h x h1 (by omega))
  rwa [show (((hi + 1 - lo).toNat : Nat) : Int) = hi + 1 - lo by omega] at this

/-- Deleting the term `c`: `g` with its `c`-th term removed and shifted. -/
def dl (g : Int → Int) (c : Int) (t : Int) : Int := if t < c then g t else g (t + 1)

theorem isum_dl {x y : Int} (g : Int → Int) (c : Int) (h : x ≤ y + 1) :
    isum x y (dl g c) + g (max x (min c (y + 1))) = isum x (y + 1) g := by
  by_cases h1 : y < c
  · rw [show max x (min c (y + 1)) = y + 1 by omega]
    rw [isum_congr (g := g) (fun i _ hi => by unfold dl; rw [if_pos (by omega)])]
    by_cases h2 : x ≤ y
    · rw [isum_snoc g (hi := y + 1) (by omega)]; simp
    · rw [isum_of_lt (by omega), show y + 1 = x by omega, isum_single]; ring
  · by_cases h2 : c ≤ x
    · rw [show max x (min c (y + 1)) = x by omega]
      by_cases h3 : x ≤ y
      · rw [isum_cons g (lo := x) (hi := y + 1) (by omega)]
        have : isum x y (dl g c) = isum (x + 1) (y + 1) g := by
          have := isum_shift (lo := x) (hi := y) g 1
          rw [this]
          apply isum_congr
          intro i hi1 hi2
          unfold dl; rw [if_neg (by omega)]
        rw [this]; ring
      · rw [isum_of_lt (by omega), show x = y + 1 by omega, isum_single]; simp
    · rw [show max x (min c (y + 1)) = c by omega]
      have hs : isum x y (dl g c) = isum x (c - 1) g + isum c y (fun t => g (t + 1)) := by
        rw [isum_split (dl g c) (m := c - 1) (by omega) (by omega), show c - 1 + 1 = c by ring]
        congr 1
        · apply isum_congr
          intro i hi1 hi2
          unfold dl; rw [if_pos (by omega)]
        · apply isum_congr
          intro i hi1 hi2
          unfold dl; rw [if_neg (by omega)]
      rw [hs, isum_split g (lo := x) (m := c - 1) (hi := y + 1) (by omega) (by omega),
        show c - 1 + 1 = c by ring,
        isum_cons g (lo := c) (hi := y + 1) (by omega)]
      have : isum c y (fun t => g (t + 1)) = isum (c + 1) (y + 1) g := by
        rw [← isum_shift (lo := c) (hi := y) g 1]
      rw [this]; ring


/-! ## Lemma 9.2 (for the sums of condition W3, with the first term of the second sum negative) -/

theorem lemma92 {u v : Int → Int} {M : Int}
    (hu : ∀ i, 2 ≤ i → i ≤ M → u i = 1 ∨ u i = -1)
    (hv : ∀ i, 2 ≤ i → i ≤ M → v i = 1 ∨ v i = -1)
    (huv : ∀ i, 2 ≤ i → i ≤ M → u i ≤ v i)
    {k0 : Int} (h1 : isum 2 (2 * k0) u < 0) (h2 : isum (2 * k0 + 1) M v < 0) :
    ∃ k : Int, 1 ≤ k ∧ 2 * k + 1 ≤ M ∧ isum 2 (2 * k) u < 0 ∧ isum (2 * k + 1) M v < 0 ∧
      v (2 * k + 1) = -1 := by
  have hk0 : 1 ≤ k0 := by
    by_contra h
    rw [isum_of_lt (by omega)] at h1; omega
  -- a maximal `k`
  have key : ∀ m : Nat, ∀ k : Int, k0 ≤ k → M - 2 * k ≤ m → isum (2 * k + 1) M v < 0 →
      ∃ k' : Int, k ≤ k' ∧ isum (2 * k' + 1) M v < 0 ∧ 0 ≤ isum (2 * k' + 3) M v := by
    intro m
    induction m with
    | zero =>
      intro k hk hm hs
      rw [isum_of_lt (by omega)] at hs; omega
    | succ m ih =>
      intro k hk hm hs
      by_cases h : 0 ≤ isum (2 * k + 3) M v
      · exact ⟨k, le_rfl, hs, h⟩
      · obtain ⟨k', hk', hs', h'⟩ := ih (k + 1) (by omega) (by push_cast at hm; omega)
          (by rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring]; omega)
        exact ⟨k', by omega, hs', h'⟩
  obtain ⟨k, hkk, hs, hn⟩ := key (M - 2 * k0).toNat k0 le_rfl (by omega) h2
  have hM : 2 * k + 1 ≤ M := by
    by_contra h
    rw [isum_of_lt (by omega)] at hs; omega
  have hrest : -1 ≤ isum (2 * k + 2) M v := by
    by_cases h : 2 * k + 2 ≤ M
    · rw [isum_cons v h, show 2 * k + 2 + 1 = 2 * k + 3 by ring]
      have := hv (2 * k + 2) (by omega) h
      omega
    · rw [isum_of_lt (by omega)]; omega
  have hcons : isum (2 * k + 1) M v = v (2 * k + 1) + isum (2 * k + 2) M v := by
    rw [isum_cons v hM, show 2 * k + 1 + 1 = 2 * k + 2 by ring]
  have hv1 : v (2 * k + 1) = -1 := by
    have := hv (2 * k + 1) (by omega) hM
    omega
  refine ⟨k, by omega, hM, ?_, hs, hv1⟩
  -- `S₁(k) < 0`
  have hsplit1 : isum 2 (2 * k) u = isum 2 (2 * k0) u + isum (2 * k0 + 1) (2 * k) u :=
    isum_split u (by omega) (by omega)
  have hsplit2 : isum (2 * k0 + 1) M v = isum (2 * k0 + 1) (2 * k) v + isum (2 * k + 1) M v :=
    isum_split v (by omega) (by omega)
  have hmono : isum (2 * k0 + 1) (2 * k) u ≤ isum (2 * k0 + 1) (2 * k) v :=
    isum_mono (fun i hi1 hi2 => huv i (by omega) (by omega))
  have hpar := isum_parity (f := u) (lo := 2) (hi := 2 * k) (by omega)
    (fun i hi1 hi2 => hu i hi1 (by omega))
  omega

/-! ## Basic facts about the matrix -/

/-- The row of the original deal corresponding to row `p` of the deal with row `i` deleted. -/
def rk (i p : Int) : Int := if p < i then p else p + 1

/-- Row `r` of the diagonal `D`. -/
def dg (M : Nat) (e : List Bool) (D r : Int) : Int := A M e r (r + D)

theorem entry_all {n : Nat} {d d' : List Bool} {i j : Int} (h : IsDel n d d' i j) (p q : Int) :
    A n d' p q = A (n + 1) d (rk i p) (rk j q) := by
  by_cases hp : 1 ≤ p ∧ p ≤ n ∧ 1 ≤ q ∧ q ≤ n
  · exact h.entry p q hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  · rw [A_out hp]
    symm
    apply A_out
    have := h.i1; have := h.i2; have := h.j1; have := h.j2
    unfold rk
    rintro ⟨h1, h2, h3, h4⟩
    apply hp
    split_ifs at h1 h2 h3 h4 <;> omega

theorem a_le {M : Nat} {e : List Bool} (he : e ∈ deals M) {i j i' j' : Int}
    (hi1 : 1 ≤ i) (hii : i ≤ i') (hi' : i' ≤ M) (hj1 : 1 ≤ j') (hjj : j' ≤ j) (hj : j ≤ M) :
    A M e i j ≤ A M e i' j' := by
  rcases A_pm he hi1 (by omega) (by omega) hj with h | h
  · rw [A_mono he hi1 hii hi' hj1 hjj hj h, h]
  · have := (A_bounds M e i' j').1
    omega

theorem col_row (M : Nat) (e : List Bool) (D x y : Int) :
    isum x y (fun i => A M e (i - D) i) = isum (x - D) (y - D) (dg M e D) := by
  have := isum_shift (lo := x) (hi := y) (dg M e D) (-D)
  rw [show x - D = x + -D by ring, show y - D = y + -D by ring, this]
  apply isum_congr
  intro i _ _
  unfold dg
  rw [show i + -D + D = i by ring, show i + -D = i - D by ring]

theorem T_nonpos' {M : Nat} {e : List Bool} {k : Int} (hk : k ≤ 0) (hkn : -(M : Int) < k) :
    T M e k = isum 1 (M + k) (fun j => A M e (j - k) j) := by
  rw [T_of_nonpos hk hkn]
  unfold isum
  rw [show ((M : Int) + k + 1 - 1).toNat = (M + k).toNat by omega]

/-- The `H`-level conclusion: if `H̲' ≥ x − 1`, `H̄' ≥ x`, West keeps the ace, and condition W3
fails when `H̲' = x - 1`, then `H' ≥ x`. -/
theorem H_ge {m : Nat} {e : List Bool} (he : e ∈ deals m) (hm : 1 ≤ m) (hW : A m e m m = 1)
    {x : Int} (h1 : x - 1 ≤ Hlo m e) (h2 : x ≤ Hhi m e)
    (h3 : Hlo m e = x - 1 → Hhi m e = x → ∀ k : Int,
      ¬ ((isum 2 (2 * k) fun i => A m e (i - Hhi m e) i) < 0 ∧
        (isum (2 * k + 1) (m + Hlo m e - 1) fun i => A m e (i - Hlo m e) i) < 0)) :
    x ≤ H m e := by
  have hb := Hlo_le_Hhi he
  rcases H_mem m e with h | h
  · by_cases hl : x ≤ Hlo m e
    · omega
    · have hlo : Hlo m e = x - 1 := by omega
      have hhi : Hhi m e = x := by omega
      have hne : Hlo m e ≠ Hhi m e := by omega
      have hea : eastAce m e = false := by
        by_contra hh
        have := (eastAce_iff he hm).1 (by simpa using hh)
        omega
      unfold H at h
      rw [if_neg hne, hea] at h
      simp only [Bool.false_eq_true, if_false] at h
      split_ifs at h with hc
      · exfalso
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
        obtain ⟨k, hk⟩ := (condW3_iff hc1).1 hc3
        exact h3 hlo hhi k hk
      · omega
  · omega

theorem dg_bounds (M : Nat) (e : List Bool) (D r : Int) : -1 ≤ dg M e D r ∧ dg M e D r ≤ 1 :=
  A_bounds M e r (r + D)

theorem T_def (M : Nat) (e : List Bool) (k : Int) : T M e k = isum 1 M (dg M e k) := rfl

/-- `T_k > 0` forces `H̲ ≥ k` and `H̄ ≥ k + 1`. -/
theorem bars_of_T_pos {m : Nat} {e : List Bool} (he : e ∈ deals m) {k : Int}
    (h1 : -(m : Int) < k) (h2 : k < m) (hT : 0 < T m e k) : k ≤ Hlo m e ∧ k + 1 ≤ Hhi m e := by
  have hlo := le_Hlo_of_T_nonneg he h1 h2 hT.le
  have hb := Hlo_le_Hhi he
  refine ⟨hlo, ?_⟩
  by_contra h
  have heq : Hlo m e = Hhi m e := by omega
  have := T_Hlo_eq_zero he heq (by omega) (by omega)
  have hk : Hlo m e = k := by omega
  rw [hk] at this
  omega

/-- Row form of `H_ge`. -/
theorem H_ge_row {m : Nat} {e : List Bool} (he : e ∈ deals m) (hm : 1 ≤ m) (hW : A m e m m = 1)
    {x : Int} (h1 : x - 1 ≤ Hlo m e) (h2 : x ≤ Hhi m e)
    (h3 : Hlo m e = x - 1 → Hhi m e = x → ∀ k : Int,
      ¬ ((isum (2 - x) (2 * k - x) (dg m e x)) < 0 ∧
        (isum (2 * k + 1 - (x - 1)) ((m : Int) - 1) (dg m e (x - 1))) < 0)) :
    x ≤ H m e := by
  apply H_ge he hm hW h1 h2
  intro hlo hhi k
  rw [hlo, hhi]
  have := h3 hlo hhi k
  rw [col_row, col_row] at *
  simpa [show (m : Int) + (x - 1) - 1 - (x - 1) = (m : Int) - 1 by ring] using this

/-- Lemma 9.2 in row form (for `x ≤ 1`). -/
theorem lemma92_row {m : Nat} {e : List Bool} (he : e ∈ deals m) {x : Int} (hx : x ≤ 1) {k0 : Int}
    (h1 : isum (2 - x) (2 * k0 - x) (dg m e x) < 0)
    (h2 : isum (2 * k0 + 1 - (x - 1)) ((m : Int) - 1) (dg m e (x - 1)) < 0) :
    ∃ k : Int, 1 ≤ k ∧ 2 * k + 1 ≤ (m : Int) + x - 2 ∧
      isum (2 - x) (2 * k - x) (dg m e x) < 0 ∧
      isum (2 * k + 1 - (x - 1)) ((m : Int) - 1) (dg m e (x - 1)) < 0 ∧
      A m e (2 * k + 1 - (x - 1)) (2 * k + 1) = -1 := by
  have c1 := col_row m e x 2 (2 * k0)
  have c2 := col_row m e (x - 1) (2 * k0 + 1) ((m : Int) + (x - 1) - 1)
  rw [show (m : Int) + (x - 1) - 1 - (x - 1) = (m : Int) - 1 by ring] at c2
  rw [← c1] at h1
  rw [← c2] at h2
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := lemma92
    (u := fun i => A m e (i - x) i) (v := fun i => A m e (i - (x - 1)) i)
    (M := (m : Int) + (x - 1) - 1)
    (fun i hi1 hi2 => A_pm he (by omega) (by omega) (by omega) (by omega))
    (fun i hi1 hi2 => A_pm he (by omega) (by omega) (by omega) (by omega))
    (fun i hi1 hi2 => a_le he (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    h1 h2
  refine ⟨k, hk1, by omega, ?_, ?_, hk5⟩
  · rw [col_row] at hk3; exact hk3
  · rw [col_row] at hk4
    rwa [show (m : Int) + (x - 1) - 1 - (x - 1) = (m : Int) - 1 by ring] at hk4

/-! ## Facts about a class III deal -/

theorem T_two {M : Nat} {e : List Bool} (hM : 2 ≤ M) :
    T M e (2 - (M : Int)) = A M e ((M : Int) - 1) 1 + A M e M 2 := by
  rw [T_nonpos' (by omega) (by omega)]
  rw [show (M : Int) + (2 - (M : Int)) = 2 by ring, isum_cons _ (by omega),
    show (1 : Int) + 1 = 2 by ring, isum_single]
  rw [show (1 : Int) - (2 - (M : Int)) = (M : Int) - 1 by ring,
    show (2 : Int) - (2 - (M : Int)) = M by ring]

theorem facts {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1))
    (hne : Hlo (n + 1) d ≠ Hhi (n + 1) d) (hc : ClassIII (n + 1) d) :
    Hhi (n + 1) d = Hlo (n + 1) d + 1 ∧ -((n : Int) + 1) < Hlo (n + 1) d ∧
    Hhi (n + 1) d < (n : Int) + 1 ∧ 0 < T (n + 1) d (Hlo (n + 1) d) ∧
    T (n + 1) d (Hhi (n + 1) d) < 0 ∧ A (n + 1) d (n + 1) (n + 1) = 1 ∧ Hlo (n + 1) d ≤ 0 ∧
    isum (2 - Hlo (n + 1) d) n (dg (n + 1) d (Hlo (n + 1) d)) ≤ 0 ∧
    (∀ k : Int, ¬ (isum (2 - (Hlo (n + 1) d + 1)) (2 * k - (Hlo (n + 1) d + 1))
        (dg (n + 1) d (Hlo (n + 1) d + 1)) < 0 ∧
      isum (2 * k + 1 - Hlo (n + 1) d) n (dg (n + 1) d (Hlo (n + 1) d)) < 0)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Hbars_split hd hne
  push_cast at h2 h3
  obtain ⟨hea, hW1, hW2, hW3⟩ := hc
  have hW : A (n + 1) d (n + 1) (n + 1) = 1 := by
    have h := eastAce_iff hd (by omega : 1 ≤ n + 1)
    rw [hea] at h
    have := A_pm hd (i := ((n + 1 : Nat) : Int)) (j := ((n + 1 : Nat) : Int)) (by push_cast; omega)
      le_rfl (by push_cast; omega) le_rfl
    have h' : ¬ A (n + 1) d ((n + 1 : Nat) : Int) ((n + 1 : Nat) : Int) = -1 := fun hh =>
      by simpa using h.2 hh
    push_cast at this h' ⊢
    omega
  have hL : Hlo (n + 1) d ≤ 0 := by simpa [condW1] using hW1
  refine ⟨h1, h2, h3, h4, h5, hW, hL, ?_, ?_⟩
  · have := hW2
    simp only [condW2, decide_eq_true_eq] at this
    rw [col_row] at this
    rw [show ((n + 1 : Nat) : Int) - 1 + Hlo (n + 1) d - Hlo (n + 1) d = n by push_cast; ring] at this
    rwa [show (2 : Int) - Hlo (n + 1) d = 2 - Hlo (n + 1) d from rfl] at this
  · intro k hk
    have hn : ¬ ∃ k : Int, (isum 2 (2 * k) fun i => A (n + 1) d (i - Hhi (n + 1) d) i) < 0 ∧
      (isum (2 * k + 1) (((n + 1 : Nat) : Int) + Hlo (n + 1) d - 1)
        fun i => A (n + 1) d (i - Hlo (n + 1) d) i) < 0 := by
      intro h
      have := (condW3_iff hW1).2 h
      rw [hW3] at this; exact absurd this (by simp)
    apply hn
    refine ⟨k, ?_, ?_⟩
    · rw [col_row, h1]; exact hk.1
    · rw [col_row, show ((n + 1 : Nat) : Int) + Hlo (n + 1) d - 1 - Hlo (n + 1) d = n by push_cast; ring]
      exact hk.2

theorem W_bound {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1))
    (hne : Hlo (n + 1) d ≠ Hhi (n + 1) d) (hc : ClassIII (n + 1) d)
    (hpar : ((n : Int) + 1 + Hhi (n + 1) d) % 2 = 0) : 3 ≤ (n : Int) + 1 + Hlo (n + 1) d := by
  obtain ⟨h1, h2, h3, h4, h5, hW, hL, -⟩ := facts hd hne hc
  by_contra hlt
  have hLe : Hlo (n + 1) d = 1 - ((n : Int) + 1) := by omega
  have hU : Hhi (n + 1) d = 2 - (((n + 1 : Nat)) : Int) := by push_cast; omega
  have hn : 1 ≤ n := by omega
  rw [hU, T_two (by omega)] at h5
  have h6 : A (n + 1) d ((n + 1 : Nat) : Int) 2 = 1 :=
    A_mono hd (i := ((n + 1 : Nat) : Int)) (j := ((n + 1 : Nat) : Int)) (i' := ((n + 1 : Nat) : Int))
      (j' := 2) (by push_cast; omega) le_rfl (by push_cast; omega) (by omega)
      (by push_cast; omega) (by push_cast; omega) (by simpa using hW)
  have := (A_bounds (n + 1) d (((n + 1 : Nat) : Int) - 1) 1).1
  omega

theorem exists_max {P : Int → Prop} {b z0 : Int} (hb : ∀ z, P z → z ≤ b) (h0 : P z0) :
    ∃ m, P m ∧ ∀ z, P z → z ≤ m := by
  have key : ∀ N : Nat, ∀ z0 : Int, (b - z0).toNat ≤ N → P z0 → ∃ m, P m ∧ ∀ z, P z → z ≤ m := by
    intro N
    induction N with
    | zero =>
      intro z0 h h0
      exact ⟨z0, h0, fun z hz => by have := hb z hz; have := hb z0 h0; omega⟩
    | succ N ih =>
      intro z0 h h0
      by_cases hz : ∃ z, P z ∧ z0 < z
      · obtain ⟨z, hz1, hz2⟩ := hz
        exact ih z (by have := hb z hz1; omega) hz1
      · push_neg at hz
        exact ⟨z0, h0, fun z hz' => hz z hz'⟩
  have := hb z0 h0
  exact key (b - z0).toNat z0 le_rfl h0

/-- The least element, by reflection. -/
theorem exists_min {P : Int → Prop} {b z0 : Int} (hb : ∀ z, P z → b ≤ z) (h0 : P z0) :
    ∃ m, P m ∧ ∀ z, P z → m ≤ z := by
  obtain ⟨m, hm1, hm2⟩ := exists_max (P := fun z => P (-z)) (b := -b) (z0 := -z0)
    (fun z hz => by have := hb _ hz; omega) (by simpa using h0)
  exact ⟨-m, hm1, fun z hz => by have := hm2 (-z) (by simpa using hz); omega⟩

theorem exists_m {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1)) {L : Int} (hL : L ≤ 0)
    (hb : 3 ≤ (n : Int) + 1 + L) (hW : A (n + 1) d (n + 1) (n + 1) = 1)
    (hW2 : isum (2 - L) n (dg (n + 1) d L) ≤ 0) :
    ∃ m : Int, 2 - L ≤ m ∧ m ≤ n ∧ dg (n + 1) d L m = -1 ∧
      ∀ r : Int, m < r → r ≤ n → dg (n + 1) d L r = 1 := by
  have hpm : ∀ r : Int, 2 - L ≤ r → r ≤ n → dg (n + 1) d L r = 1 ∨ dg (n + 1) d L r = -1 := by
    intro r h1 h2
    unfold dg
    exact A_pm hd (n := n + 1) (by omega) (by push_cast; omega) (by omega) (by push_cast; omega)
  have hex : ∃ r : Int, 2 - L ≤ r ∧ r ≤ n ∧ dg (n + 1) d L r = -1 := by
    by_contra hh
    push_neg at hh
    have hall : ∀ i, 2 - L ≤ i → i ≤ n → dg (n + 1) d L i = 1 := by
      intro i h1 h2
      rcases hpm i h1 h2 with h | h
      · exact h
      · exact absurd h (hh i h1 h2)
    rw [isum_cons _ (by omega), hall (2 - L) le_rfl (by omega)] at hW2
    have := isum_le_one_of (lo := 2 - L + 1) (hi := n) (f := dg (n + 1) d L)
      (fun i h1 h2 => hall i (by omega) h2)
    omega
  obtain ⟨z0, hz0⟩ := hex
  obtain ⟨m, ⟨hm1, hm2, hm3⟩, hm⟩ := exists_max (P := fun r => 2 - L ≤ r ∧ r ≤ n ∧ dg (n + 1) d L r = -1)
    (b := n) (fun z hz => hz.2.1) hz0
  refine ⟨m, hm1, hm2, hm3, fun r h1 h2 => ?_⟩
  rcases hpm r (by omega) h2 with h | h
  · exact h
  · exact absurd (hm r ⟨by omega, h2, h⟩) (by omega)

/-! ## Case III(W): East takes the trick (`A m j = -1`) -/

theorem pw_east_a {n : Nat} {d d' : List Bool} (hd : d ∈ deals (n + 1)) {m j : Int}
    (hdel : IsDel n d d' m j) (hE : A (n + 1) d m j = -1) {p q : Int} (hp1 : 1 ≤ p) (hp : p < m)
    (hq : q ≤ n) : A n d' p q = A (n + 1) d p q := by
  have := hdel.i1; have := hdel.i2; have := hdel.j1; have := hdel.j2
  rw [entry_all hdel]
  have hp' : rk m p = p := by unfold rk; rw [if_pos hp]
  rw [hp']
  by_cases hqj : q < j
  · have : rk j q = q := by unfold rk; rw [if_pos hqj]
    rw [this]
  · have : rk j q = q + 1 := by unfold rk; rw [if_neg hqj]
    rw [this]
    have e1 := a_le hd (i := p) (j := q) (i' := m) (j' := j) hp1 hp.le (by omega) (by omega)
      (by omega) (by omega)
    have e2 := a_le hd (i := p) (j := q + 1) (i' := m) (j' := j) hp1 hp.le (by omega) (by omega)
      (by omega) (by omega)
    have := (A_bounds (n + 1) d p q).1
    have := (A_bounds (n + 1) d p (q + 1)).1
    omega

theorem pw_east_b {n : Nat} {d d' : List Bool} (hd : d ∈ deals (n + 1)) {m j : Int}
    (hdel : IsDel n d d' m j) {p q : Int} (hp : m ≤ p) (hp2 : p ≤ n) (hq1 : 1 ≤ q) (hq : q ≤ n) :
    A (n + 1) d (p + 1) (q + 1) ≤ A n d' p q := by
  have := hdel.i1; have := hdel.i2; have := hdel.j1; have := hdel.j2
  rw [entry_all hdel]
  have hp' : rk m p = p + 1 := by unfold rk; rw [if_neg (by omega)]
  rw [hp']
  unfold rk
  apply a_le hd (by omega) le_rfl (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by omega)

theorem W_a {n : Nat} {d d' : List Bool} (hd : d ∈ deals (n + 1)) {L : Int} (hL : L ≤ 0)
    (hb : 3 ≤ (n : Int) + 1 + L) (hW : A (n + 1) d (n + 1) (n + 1) = 1)
    (hT : 0 < T (n + 1) d L)
    (hno : ∀ k : Int, ¬ (isum (2 - (L + 1)) (2 * k - (L + 1)) (dg (n + 1) d (L + 1)) < 0 ∧
      isum (2 * k + 1 - L) n (dg (n + 1) d L) < 0))
    {m j : Int} (hm1 : 2 - L ≤ m) (hm2 : m ≤ n) (hm3 : dg (n + 1) d L m = -1)
    (hm4 : ∀ r : Int, m < r → r ≤ n → dg (n + 1) d L r = 1)
    (hdel : IsDel n d d' m j) (hE : A (n + 1) d m j = -1) : L + 1 ≤ H n d' := by
  have hd' := hdel.mem'
  have hn : 2 ≤ n := by omega
  have hj1 := hdel.j1; have hj2 := hdel.j2
  -- pointwise comparison on a diagonal `D` (`p + D ≥ 1`, `≤ n` when `p ≥ m`)
  have pw : ∀ D p : Int, 1 ≤ p → p ≤ n → p + D ≤ n → (p < m → dg n d' D p = dg (n + 1) d D p) ∧
      (m ≤ p → 1 ≤ p + D → dg (n + 1) d D (p + 1) ≤ dg n d' D p) := by
    intro D p hp1 hp2 hpD
    constructor
    · intro hp
      unfold dg
      exact pw_east_a hd hdel hE hp1 hp hpD
    · intro hp hpD1
      unfold dg
      have := pw_east_b hd hdel hp hp2 hpD1 hpD
      rw [show p + 1 + D = p + D + 1 by ring]
      exact this
  -- `T'_L ≥ T_L + 1`
  have hT' : 0 < T n d' L := by
    rw [T_def] at hT ⊢
    have e1 : isum 1 n (dl (dg (n + 1) d L) m) ≤ isum 1 n (dg n d' L) :=
      isum_mono (fun p hp1 hp2 => by
        unfold dl
        by_cases hp : p < m
        · rw [if_pos hp, (pw L p hp1 hp2 (by omega)).1 hp]
        · rw [if_neg hp]; exact (pw L p hp1 hp2 (by omega)).2 (by omega) (by omega))
    have e2 := isum_dl (dg (n + 1) d L) m (x := 1) (y := n) (by omega)
    rw [show max 1 (min m ((n : Int) + 1)) = m by omega, hm3] at e2
    push_cast at hT
    omega
  have hbars := bars_of_T_pos hd' (m := n) (by omega) (by omega) hT'
  have hn1 : 1 ≤ n := by omega
  apply H_ge_row hd' hn1 _ (x := L + 1) (by omega) hbars.2
  · intro hlo hhi k hk
    rw [add_sub_cancel_right] at hk
    obtain ⟨hk1, hk2⟩ := hk
    have hk1' : 1 ≤ k := by
      by_contra h; rw [isum_of_lt (by omega)] at hk1; omega
    have hk2' : 2 * k + 1 - L ≤ (n : Int) - 1 := by
      by_contra h; rw [isum_of_lt (by omega)] at hk2; omega
    have hkm : 2 * k + 1 - L ≤ m := by
      by_contra h
      have := isum_nonneg (lo := 2 * k + 1 - L) (hi := (n : Int) - 1) (f := dg n d' L)
        (fun p hp1 hp2 => by
          have h1 := (pw L p (by omega) (by omega) (by omega)).2 (by omega) (by omega)
          have h2 := hm4 (p + 1) (by omega) (by omega)
          omega)
      omega
    apply hno k
    constructor
    · have : isum (2 - (L + 1)) (2 * k - (L + 1)) (dg (n + 1) d (L + 1)) =
          isum (2 - (L + 1)) (2 * k - (L + 1)) (dg n d' (L + 1)) :=
        isum_congr (fun r hr1 hr2 =>
          ((pw (L + 1) r (by omega) (by omega) (by omega)).1 (by omega)).symm)
      rw [this]; exact hk1
    · have e1 : isum (2 * k + 1 - L) ((n : Int) - 1) (dl (dg (n + 1) d L) m) ≤
          isum (2 * k + 1 - L) ((n : Int) - 1) (dg n d' L) :=
        isum_mono (fun p hp1 hp2 => by
          unfold dl
          by_cases hp : p < m
          · rw [if_pos hp, (pw L p (by omega) (by omega) (by omega)).1 hp]
          · rw [if_neg hp]; exact (pw L p (by omega) (by omega) (by omega)).2 (by omega) (by omega))
      have e2 := isum_dl (dg (n + 1) d L) m (x := 2 * k + 1 - L) (y := (n : Int) - 1) (by omega)
      rw [show max (2 * k + 1 - L) (min m ((n : Int) - 1 + 1)) = m by omega, hm3,
        show (n : Int) - 1 + 1 = n by ring] at e2
      omega
  · have := hdel.i2
    rw [entry_all hdel]
    have h1 : rk m n = n + 1 := by unfold rk; rw [if_neg (by omega)]
    rw [h1]
    have hj : 1 ≤ rk j n ∧ rk j n ≤ n + 1 := by unfold rk; split_ifs <;> omega
    have := A_mono hd (i := ((n + 1 : Nat) : Int)) (j := ((n + 1 : Nat) : Int))
      (i' := ((n : Int) + 1)) (j' := rk j n) (by push_cast; omega) (by push_cast; omega)
      (by push_cast; omega) hj.1 (by push_cast; omega) (by push_cast; omega) (by simpa using hW)
    exact this

theorem isum_zero_of {lo hi : Int} {f : Int → Int} (h : ∀ i, lo ≤ i → i ≤ hi → f i = 0) :
    isum lo hi f = 0 := by
  have : isum lo hi (fun _ => (0 : Int)) = 0 := by
    unfold isum
    exact sumFrom_eq_zero (fun _ _ _ => rfl)
  rw [← this]
  exact isum_congr h

theorem ace_after {n : Nat} {d d' : List Bool} {i j : Int} (hd : d ∈ deals (n + 1))
    (hdel : IsDel n d d' i j) (hi : i ≤ n) (hW : A (n + 1) d (n + 1) (n + 1) = 1) :
    A n d' n n = 1 := by
  have := hdel.i1; have := hdel.j1; have := hdel.j2
  rw [entry_all hdel]
  have h1 : rk i n = n + 1 := by unfold rk; rw [if_neg (by omega)]
  rw [h1]
  have hj : 1 ≤ rk j n ∧ rk j n ≤ n + 1 := by unfold rk; split_ifs <;> omega
  exact A_mono hd (i := ((n + 1 : Nat) : Int)) (j := ((n + 1 : Nat) : Int))
    (i' := ((n : Int) + 1)) (j' := rk j n) (by push_cast; omega) (by push_cast; omega)
    (by push_cast; omega) hj.1 (by push_cast; omega) (by push_cast; omega) (by simpa using hW)

/-! ## Case III(W): East holds up (West wins the trick) -/

theorem pw_west_a {n : Nat} {d d' : List Bool} (hd : d ∈ deals (n + 1)) {m j : Int}
    (hdel : IsDel n d d' m j) {p q : Int} (hp1 : 1 ≤ p) (hp : p < m) (hq1 : 1 ≤ q)
    (hq : q ≤ n) : A (n + 1) d p (q + 1) ≤ A n d' p q := by
  have := hdel.i1; have := hdel.i2; have := hdel.j1; have := hdel.j2
  rw [entry_all hdel]
  have hp' : rk m p = p := by unfold rk; rw [if_pos hp]
  rw [hp']
  unfold rk
  exact a_le hd hp1 le_rfl (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega)

theorem pw_west_b {n : Nat} {d d' : List Bool} (hd : d ∈ deals (n + 1)) {m j : Int}
    (hdel : IsDel n d d' m j) {p q : Int} (hp : m ≤ p) (hp2 : p ≤ n) (hq1 : 1 ≤ q)
    (hq : q ≤ n - 1) : A (n + 1) d (p + 1) (q + 2) ≤ A n d' p q := by
  have := hdel.i1; have := hdel.i2; have := hdel.j1; have := hdel.j2
  rw [entry_all hdel]
  have hp' : rk m p = p + 1 := by unfold rk; rw [if_neg (by omega)]
  rw [hp']
  unfold rk
  exact a_le hd (by omega) le_rfl (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by omega)

theorem W_b {n : Nat} {d d' : List Bool} (hd : d ∈ deals (n + 1)) {L : Int} (hL : L ≤ 0)
    (hb : 3 ≤ (n : Int) + 1 + L) (hW : A (n + 1) d (n + 1) (n + 1) = 1)
    (hT : 0 < T (n + 1) d L)
    (hno : ∀ k : Int, ¬ (isum (2 - (L + 1)) (2 * k - (L + 1)) (dg (n + 1) d (L + 1)) < 0 ∧
      isum (2 * k + 1 - L) n (dg (n + 1) d L) < 0))
    {m j : Int} (hm1 : 2 - L ≤ m) (hm2 : m ≤ n) (hm3 : dg (n + 1) d L m = -1)
    (hm4 : ∀ r : Int, m < r → r ≤ n → dg (n + 1) d L r = 1)
    (hdel : IsDel n d d' m j) : L ≤ H n d' := by
  have hd' := hdel.mem'
  have hn : 2 ≤ n := by omega
  -- pointwise comparison with the diagonal `L - 1` of `d'`
  have hpt : ∀ p : Int, 2 - L ≤ p → p ≤ n →
      dl (dg (n + 1) d L) m p ≤ dg n d' (L - 1) p := by
    intro p hp1 hp2
    unfold dl
    by_cases hp : p < m
    · rw [if_pos hp]
      have := pw_west_a hd hdel (p := p) (q := p + L - 1) (by omega) hp (by omega) (by omega)
      unfold dg
      rw [show p + (L - 1) = p + L - 1 by ring]
      rw [show p + L - 1 + 1 = p + L by ring] at this
      exact this
    · rw [if_neg hp]
      have := pw_west_b hd hdel (p := p) (q := p + L - 1) (by omega) (by omega) (by omega)
        (by omega)
      unfold dg
      rw [show p + (L - 1) = p + L - 1 by ring, show p + 1 + L = p + L - 1 + 2 by ring]
      exact this
  -- `T'_{L-1} > 0`
  have hT' : 0 < T n d' (L - 1) := by
    rw [T_def] at hT ⊢
    have hsp : isum 1 n (dg n d' (L - 1)) =
        isum 1 (1 - L) (dg n d' (L - 1)) + isum (2 - L) n (dg n d' (L - 1)) := by
      have := isum_split (dg n d' (L - 1)) (lo := 1) (m := 1 - L) (hi := n) (by omega) (by omega)
      rw [show 1 - L + 1 = 2 - L by ring] at this
      exact this
    have h0 : isum 1 (1 - L) (dg n d' (L - 1)) = 0 :=
      isum_zero_of (fun p hp1 hp2 => by
        unfold dg; apply A_out; omega)
    have e1 : isum (2 - L) n (dl (dg (n + 1) d L) m) ≤ isum (2 - L) n (dg n d' (L - 1)) :=
      isum_mono (fun p hp1 hp2 => hpt p hp1 hp2)
    have e2 := isum_dl (dg (n + 1) d L) m (x := 2 - L) (y := (n : Int)) (by omega)
    rw [show max (2 - L) (min m ((n : Int) + 1)) = m by omega, hm3] at e2
    have hs3 : isum 1 ((n : Int) + 1) (dg (n + 1) d L) =
        isum 1 (1 - L) (dg (n + 1) d L) + isum (2 - L) ((n : Int) + 1) (dg (n + 1) d L) := by
      have := isum_split (dg (n + 1) d L) (lo := 1) (m := 1 - L) (hi := (n : Int) + 1)
        (by omega) (by omega)
      rw [show 1 - L + 1 = 2 - L by ring] at this
      exact this
    have e4 : isum 1 (1 - L) (dg (n + 1) d L) ≤ 1 := by
      rw [isum_snoc _ (by omega), show 1 - L - 1 = -L by ring]
      have : isum 1 (-L) (dg (n + 1) d L) = 0 :=
        isum_zero_of (fun p hp1 hp2 => by unfold dg; apply A_out; omega)
      have := (A_bounds (n + 1) d (1 - L) (1 - L + L)).2
      unfold dg at *
      omega
    push_cast at hT
    omega
  have hbars := bars_of_T_pos hd' (m := n) (k := L - 1) (by omega) (by omega) hT'
  have hn1 : 1 ≤ n := by omega
  apply H_ge_row hd' hn1 (ace_after hd hdel hm2 hW) (x := L) hbars.1 (by omega)
  intro hlo hhi k hk
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨k, hk1', hk2', hs1, hs2, hfirst⟩ := lemma92_row hd' (x := L) (by omega) hk1 hk2
  -- row `p0 = 2k + 2 - L` of the first term
  have hfirst' : A n d' (2 * k + 2 - L) (2 * k + 1) = -1 := by
    rw [show 2 * k + 2 - L = 2 * k + 1 - (L - 1) by ring]; exact hfirst
  have hp0 : 2 * k + 2 - L ≤ m - 1 := by
    by_contra h
    have := pw_west_b hd hdel (p := 2 * k + 2 - L) (q := 2 * k + 1) (by omega) (by omega)
      (by omega) (by omega)
    have h2 := hm4 (2 * k + 2 - L + 1) (by omega) (by omega)
    unfold dg at h2
    rw [show 2 * k + 2 - L + 1 + L = 2 * k + 1 + 2 by ring] at h2
    omega
  have ha1 := pw_west_a hd hdel (p := 2 * k + 2 - L) (q := 2 * k + 1) (by omega) (by omega)
    (by omega) (by omega)
  have ha2 : A (n + 1) d (2 * k + 1 - L) (2 * k + 1 + 1) ≤ -1 := by
    have := a_le hd (i := 2 * k + 1 - L) (j := 2 * k + 1 + 1) (i' := 2 * k + 2 - L)
      (j' := 2 * k + 1 + 1) (by omega) (by omega) (by omega) (by omega) le_rfl (by omega)
    omega
  apply hno (k + 1)
  constructor
  · -- `S₁(k+1) ≤ S₁'(k)`
    have hc1 : isum (2 - L) (2 * k - L) (dg (n + 1) d (L + 1)) ≤
        isum (2 - L) (2 * k - L) (dg n d' L) :=
      isum_mono (fun p hp1 hp2 => by
        have := pw_west_a hd hdel (p := p) (q := p + L) (by omega) (by omega) (by omega)
          (by omega)
        unfold dg
        rw [show p + L + 1 = p + (L + 1) by ring] at this
        exact this)
    have e1 : isum (2 - (L + 1)) (2 * (k + 1) - (L + 1)) (dg (n + 1) d (L + 1)) =
        dg (n + 1) d (L + 1) (1 - L) + isum (2 - L) (2 * k - L) (dg (n + 1) d (L + 1)) +
        dg (n + 1) d (L + 1) (2 * k + 1 - L) := by
      rw [show 2 - (L + 1) = 1 - L by ring, show 2 * (k + 1) - (L + 1) = 2 * k + 1 - L by ring]
      rw [isum_cons _ (by omega), isum_snoc _ (by omega)]
      rw [show 1 - L + 1 = 2 - L by ring, show 2 * k + 1 - L - 1 = 2 * k - L by ring]
      ring
    have h1 := (A_bounds (n + 1) d (1 - L) (1 - L + (L + 1))).2
    have h2 : dg (n + 1) d (L + 1) (2 * k + 1 - L) ≤ -1 := by
      unfold dg
      rw [show 2 * k + 1 - L + (L + 1) = 2 * k + 1 + 1 by ring]
      exact ha2
    have h3 : dg (n + 1) d (L + 1) (1 - L) ≤ 1 := h1
    omega
  · -- `S₂(k+1) ≤ S₂'(k)`
    have e2 := isum_dl (dg (n + 1) d L) m (x := 2 * k + 2 - L) (y := (n : Int) - 1) (by omega)
    rw [show max (2 * k + 2 - L) (min m ((n : Int) - 1 + 1)) = m by omega, hm3,
      show (n : Int) - 1 + 1 = n by ring] at e2
    have e1 : isum (2 * k + 2 - L) ((n : Int) - 1) (dl (dg (n + 1) d L) m) ≤
        isum (2 * k + 2 - L) ((n : Int) - 1) (dg n d' (L - 1)) :=
      isum_mono (fun p hp1 hp2 => hpt p (by omega) (by omega))
    have hcons : isum (2 * k + 2 - L) n (dg (n + 1) d L) =
        dg (n + 1) d L (2 * k + 2 - L) + isum (2 * k + 2 - L + 1) n (dg (n + 1) d L) :=
      isum_cons _ (by omega)
    have hg : -1 ≤ dg (n + 1) d L (2 * k + 2 - L) := (A_bounds (n + 1) d _ _).1
    rw [show 2 * (k + 1) + 1 - L = 2 * k + 2 - L + 1 by ring]
    rw [show 2 * k + 1 - (L - 1) = 2 * k + 2 - L by ring] at hs2
    omega

theorem A_pm_aux {n : Nat} {d d' : List Bool} (hd : d ∈ deals (n + 1)) {i j : Int}
    (hdel : IsDel n d d' i j) (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) :
    A (n + 1) d i j = 1 ∨ A (n + 1) d i j = -1 :=
  A_pm hd hi1 (by push_cast; omega) hj1 (by push_cast; omega)

/-! ## Case III(E), West takes with a card below the ace -/

/-- Setting of the case: row `i` is the least row beating column `j`; column `c ≥ j` is the last
column in the block of columns equal to `j`. -/
structure Blk (n : Nat) (d : List Bool) (i j c : Int) : Prop where
  i1 : 1 ≤ i
  i2 : i ≤ n
  j1 : 1 ≤ j
  jc : j ≤ c
  c2 : c ≤ n + 1
  hij : A (n + 1) d i j = 1
  hmin : ∀ p : Int, 1 ≤ p → p < i → A (n + 1) d p j = -1
  hic : A (n + 1) d i c = 1
  hlast : ∀ q : Int, c < q → q ≤ n + 1 → A (n + 1) d i q = -1

theorem Blk.ge {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1)) {i j c : Int}
    (hB : Blk n d i j c) {r col : Int} (hr : i ≤ r) (hr2 : r ≤ n + 1) (hc1 : 1 ≤ col)
    (hc2 : col ≤ c) : A (n + 1) d r col = 1 := by
  have := hB.i1; have := hB.c2
  exact A_mono hd (i := i) (j := c) (i' := r) (j' := col) hB.i1 hr hr2 hc1 hc2 (by omega) hB.hic

theorem Blk.col {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1)) {i j c : Int}
    (hB : Blk n d i j c) {r col : Int} (hr1 : 1 ≤ r) (hr2 : r ≤ n + 1) (hc1 : j ≤ col)
    (hc2 : col ≤ c) : (r < i → A (n + 1) d r col = -1) ∧ (i ≤ r → A (n + 1) d r col = 1) := by
  have := hB.i1; have := hB.i2; have := hB.j1; have := hB.jc; have := hB.c2
  constructor
  · intro hr
    have h1 := a_le hd (i := r) (j := col) (i' := r) (j' := j) hr1 le_rfl (by omega) (by omega)
      hc1 (by omega)
    have h2 := hB.hmin r hr1 hr
    have h3 := (A_bounds (n + 1) d r col).1
    omega
  · intro hr
    exact A_mono hd (i := i) (j := c) (i' := r) (j' := col) hB.i1 hr (by omega) (by omega) hc2
      (by omega) hB.hic

theorem Blk.entry {n : Nat} {d d' : List Bool} (hd : d ∈ deals (n + 1)) {i j c : Int}
    (hB : Blk n d i j c) (hdel : IsDel n d d' i j) (p q : Int) :
    A n d' p q = A (n + 1) d (rk i p) (rk c q) := by
  rw [entry_all hdel]
  have := hB.i1; have := hB.i2; have := hB.j1; have := hB.jc; have := hB.c2
  by_cases hq : q < j
  · have e1 : rk j q = q := by unfold rk; rw [if_pos hq]
    have e2 : rk c q = q := by unfold rk; rw [if_pos (by omega)]
    rw [e1, e2]
  · by_cases hq2 : q < c
    · have e1 : rk j q = q + 1 := by unfold rk; rw [if_neg hq]
      have e2 : rk c q = q := by unfold rk; rw [if_pos hq2]
      rw [e1, e2]
      by_cases hr : 1 ≤ rk i p ∧ rk i p ≤ n + 1
      · obtain ⟨hr1, hr2⟩ := hr
        have c1 := hB.col hd hr1 hr2 (col := q) (by omega) (by omega)
        have c2 := hB.col hd hr1 hr2 (col := q + 1) (by omega) (by omega)
        by_cases hri : rk i p < i
        · rw [c1.1 hri, c2.1 hri]
        · rw [c1.2 (by omega), c2.2 (by omega)]
      · rw [A_out (n := n + 1) (by omega), A_out (n := n + 1) (by omega)]
    · have e1 : rk j q = q + 1 := by unfold rk; rw [if_neg hq]
      have e2 : rk c q = q + 1 := by unfold rk; rw [if_neg hq2]
      rw [e1, e2]

theorem Blk.pw {n : Nat} {d d' : List Bool} (hd : d ∈ deals (n + 1)) {i j c : Int}
    (hB : Blk n d i j c) (hdel : IsDel n d d' i j) (D p : Int) (hp1 : 1 ≤ p) (hp2 : p ≤ n)
    (hpD : p + D ≤ n) : dg n d' D p = dl (dg (n + 1) d D) (c - D) p := by
  have := hB.i1; have := hB.i2; have := hB.j1; have := hB.jc; have := hB.c2
  simp only [dg, dl]
  rw [hB.entry hd hdel]
  by_cases hq : p + D < c
  · rw [if_pos (by omega)]
    have e2 : rk c (p + D) = p + D := by unfold rk; rw [if_pos hq]
    rw [e2]
    by_cases hpi : p < i
    · have : rk i p = p := by unfold rk; rw [if_pos hpi]
      rw [this]
    · have e1 : rk i p = p + 1 := by unfold rk; rw [if_neg hpi]
      rw [e1]
      by_cases hq1 : 1 ≤ p + D
      · rw [hB.ge hd (r := p + 1) (col := p + D) (by omega) (by omega) (by omega) (by omega),
          hB.ge hd (r := p) (col := p + D) (by omega) (by omega) (by omega) (by omega)]
      · rw [A_out (n := n + 1) (by omega), A_out (n := n + 1) (by omega)]
  · rw [if_neg (by omega)]
    have e2 : rk c (p + D) = p + D + 1 := by unfold rk; rw [if_neg hq]
    rw [e2, show p + 1 + D = p + D + 1 by ring]
    by_cases hpi : p < i
    · have e1 : rk i p = p := by unfold rk; rw [if_pos hpi]
      rw [e1]
      have c1 := hB.hlast
      have r1 : A (n + 1) d p (p + D + 1) = -1 := by
        have h1 := a_le hd (i := p) (j := p + D + 1) (i' := i) (j' := p + D + 1) hp1 hpi.le
          (by omega) (by omega) le_rfl (by omega)
        have h2 := hB.hlast (p + D + 1) (by omega) (by omega)
        have h3 := (A_bounds (n + 1) d p (p + D + 1)).1
        omega
      have r2 : A (n + 1) d (p + 1) (p + D + 1) = -1 := by
        have h1 := a_le hd (i := p + 1) (j := p + D + 1) (i' := i) (j' := p + D + 1) (by omega)
          (by omega) (by omega) (by omega) le_rfl (by omega)
        have h2 := hB.hlast (p + D + 1) (by omega) (by omega)
        have h3 := (A_bounds (n + 1) d (p + 1) (p + D + 1)).1
        omega
      rw [r1, r2]
    · have e1 : rk i p = p + 1 := by unfold rk; rw [if_neg hpi]
      rw [e1]

theorem E_1 {n : Nat} {d d' : List Bool} (hd : d ∈ deals (n + 1)) {L : Int} (hL : L ≤ 0)
    (hb : 2 ≤ (n : Int) + 1 + L) (hpar : ((n : Int) + 1 + L) % 2 = 0)
    (hW : A (n + 1) d (n + 1) (n + 1) = 1) (hT2 : 2 ≤ T (n + 1) d L)
    (hno : ∀ k : Int, ¬ (isum (2 - (L + 1)) (2 * k - (L + 1)) (dg (n + 1) d (L + 1)) < 0 ∧
      isum (2 * k + 1 - L) n (dg (n + 1) d L) < 0))
    {i j c : Int} (hB : Blk n d i j c) (hdel : IsDel n d d' i j) : L + 1 ≤ H n d' := by
  have hd' := hdel.mem'
  have hBi1 := hB.i1; have hBi2 := hB.i2; have hBj1 := hB.j1; have hBjc := hB.jc
  have hBc2 := hB.c2
  have hn1 : 1 ≤ n := by omega
  -- `T'_L ≥ T_L - 1`
  have hT' : 0 < T n d' L := by
    rw [T_def] at hT2 ⊢
    have e1 : isum 1 n (dg n d' L) = isum 1 n (dl (dg (n + 1) d L) (c - L)) :=
      isum_congr (fun p hp1 hp2 => hB.pw hd hdel L p hp1 hp2 (by omega))
    have e2 := isum_dl (dg (n + 1) d L) (c - L) (x := 1) (y := (n : Int)) (by omega)
    have e3 := (dg_bounds (n + 1) d L (max 1 (min (c - L) ((n : Int) + 1)))).2
    push_cast at hT2
    omega
  have hbars := bars_of_T_pos hd' (m := n) (k := L) (by omega) (by omega) hT'
  apply H_ge_row hd' hn1 (ace_after hd hdel hB.i2 hW) (x := L + 1) (by omega) hbars.2
  intro hlo hhi k hk
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨k, hk1', hk2', hs1, hs2, hfirst⟩ := lemma92_row hd' (x := L + 1) (by omega) hk1 hk2
  rw [add_sub_cancel_right] at hs2 hfirst
  -- parity of `S₂'`
  have hpar2 := isum_parity (f := dg n d' L) (lo := 2 * k + 1 - L) (hi := (n : Int) - 1)
    (by omega) (fun r h1 h2 => by
      unfold dg
      exact A_pm hd' (by omega) (by omega) (by omega) (by omega))
  have hS2' : isum (2 * k + 1 - L) ((n : Int) - 1) (dg n d' L) =
      isum (2 * k + 1 - L) ((n : Int) - 1) (dl (dg (n + 1) d L) (c - L)) :=
    isum_congr (fun p hp1 hp2 => hB.pw hd hdel L p (by omega) (by omega) (by omega))
  rcases le_or_gt (2 * k + 1) c with hcA | hcB
  · -- `j > 2k`
    apply hno k
    constructor
    · have : isum (2 - (L + 1)) (2 * k - (L + 1)) (dg (n + 1) d (L + 1)) =
          isum (2 - (L + 1)) (2 * k - (L + 1)) (dg n d' (L + 1)) :=
        isum_congr (fun r hr1 hr2 => by
          rw [hB.pw hd hdel (L + 1) r (by omega) (by omega) (by omega)]
          unfold dl
          rw [if_pos (by omega)])
      rw [this]; exact hs1
    · have e2 := isum_dl (dg (n + 1) d L) (c - L) (x := 2 * k + 1 - L) (y := (n : Int) - 1)
        (by omega)
      rw [show (n : Int) - 1 + 1 = n by ring] at e2
      have e3 := (dg_bounds (n + 1) d L (max (2 * k + 1 - L) (min (c - L) n))).2
      omega
  · -- `j ≤ 2k`
    apply hno (k + 1)
    have hg1 : dg (n + 1) d L (2 * k + 1 - L + 1) = -1 := by
      have := hB.pw hd hdel L (2 * k + 1 - L) (by omega) (by omega) (by omega)
      unfold dl at this
      rw [if_neg (by omega)] at this
      rw [← this]
      unfold dg
      rw [show 2 * k + 1 - L + L = 2 * k + 1 by ring]
      exact hfirst
    constructor
    · -- `S₁(k+1)`
      have e1 : isum (2 - (L + 1)) (2 * k - (L + 1)) (dg n d' (L + 1)) =
          isum (2 - (L + 1)) (2 * k - (L + 1)) (dl (dg (n + 1) d (L + 1)) (c - (L + 1))) :=
        isum_congr (fun p hp1 hp2 => hB.pw hd hdel (L + 1) p (by omega) (by omega) (by omega))
      have e2 := isum_dl (dg (n + 1) d (L + 1)) (c - (L + 1)) (x := 2 - (L + 1))
        (y := 2 * k - (L + 1)) (by omega)
      have e3 := (dg_bounds (n + 1) d (L + 1)
        (max (2 - (L + 1)) (min (c - (L + 1)) (2 * k - (L + 1) + 1)))).2
      have e4 : isum (2 - (L + 1)) (2 * (k + 1) - (L + 1)) (dg (n + 1) d (L + 1)) =
          isum (2 - (L + 1)) (2 * k - (L + 1) + 1) (dg (n + 1) d (L + 1)) +
            dg (n + 1) d (L + 1) (2 * (k + 1) - (L + 1)) := by
        rw [isum_snoc _ (by omega), show 2 * (k + 1) - (L + 1) - 1 = 2 * k - (L + 1) + 1 by ring]
      have e5 : dg (n + 1) d (L + 1) (2 * k + 1 - L) ≤ -1 := by
        have h1 : dg (n + 1) d (L + 1) (2 * k + 1 - L) ≤ dg (n + 1) d L (2 * k + 1 - L + 1) :=
          a_le hd (i := 2 * k + 1 - L) (j := 2 * k + 1 - L + (L + 1))
            (i' := 2 * k + 1 - L + 1) (j' := 2 * k + 1 - L + 1 + L) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
        omega
      rw [show 2 * (k + 1) - (L + 1) = 2 * k + 1 - L by ring] at e4 ⊢
      omega
    · -- `S₂(k+1)`
      have e2 := isum_dl (dg (n + 1) d L) (c - L) (x := 2 * k + 1 - L) (y := (n : Int) - 1)
        (by omega)
      rw [show (n : Int) - 1 + 1 = n by ring,
        show max (2 * k + 1 - L) (min (c - L) n) = 2 * k + 1 - L by omega] at e2
      have c1 : isum (2 * k + 1 - L) n (dg (n + 1) d L) =
          dg (n + 1) d L (2 * k + 1 - L) + isum (2 * k + 1 - L + 1) n (dg (n + 1) d L) :=
        isum_cons _ (by omega)
      have c2 : isum (2 * k + 1 - L + 1) n (dg (n + 1) d L) =
          dg (n + 1) d L (2 * k + 1 - L + 1) + isum (2 * k + 1 - L + 1 + 1) n (dg (n + 1) d L) :=
        isum_cons _ (by omega)
      rw [show 2 * (k + 1) + 1 - L = 2 * k + 1 - L + 1 + 1 by ring]
      omega

/-! ## Case III(E), only the ace beats East's card -/

theorem col_neg {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1)) {j : Int}
    (hj1 : 1 ≤ j) (hj : A (n + 1) d n j = -1) {p c : Int} (hp1 : 1 ≤ p) (hp2 : p ≤ n)
    (hc1 : j ≤ c) (hc2 : c ≤ n + 1) : A (n + 1) d p c = -1 := by
  have h1 := a_le hd (i := p) (j := c) (i' := n) (j' := c) hp1 hp2 (by omega) (by omega) le_rfl
    (by omega)
  have h2 := a_le hd (i := n) (j := c) (i' := n) (j' := j) (by omega) le_rfl (by omega) hj1 hc1
    (by omega)
  have h3 := (A_bounds (n + 1) d p c).1
  omega

theorem row_top {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1))
    (hW : A (n + 1) d (n + 1) (n + 1) = 1) {c : Int} (hc1 : 1 ≤ c) (hc2 : c ≤ n + 1) :
    A (n + 1) d (n + 1) c = 1 :=
  A_mono hd (i := ((n + 1 : Nat) : Int)) (j := ((n + 1 : Nat) : Int)) (i' := ((n : Int) + 1))
    (j' := c) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega) hc1
    (by push_cast; omega) (by push_cast; omega) (by simpa using hW)

theorem E_2a {n : Nat} {d d' : List Bool} (hd : d ∈ deals (n + 1)) {L : Int} (hL : L < 0)
    (hb : 2 ≤ (n : Int) + 1 + L) (hW : A (n + 1) d (n + 1) (n + 1) = 1)
    (hT : 0 < T (n + 1) d L)
    (hno : ∀ k : Int, ¬ (isum (2 - (L + 1)) (2 * k - (L + 1)) (dg (n + 1) d (L + 1)) < 0 ∧
      isum (2 * k + 1 - L) n (dg (n + 1) d L) < 0))
    {j : Int} (hdel : IsDel n d d' 1 j) (hj : A (n + 1) d n j = -1) : L + 2 ≤ H n d' := by
  have hd' := hdel.mem'
  have hj1 := hdel.j1; have hj2 := hdel.j2
  have hn1 : 1 ≤ n := by omega
  have hent : ∀ p q : Int, 1 ≤ p → p ≤ n → q ≤ n →
      A n d' p q = A (n + 1) d (p + 1) q := by
    intro p q hp1 hp2 hq
    rw [entry_all hdel]
    have e1 : rk 1 p = p + 1 := by unfold rk; rw [if_neg (by omega)]
    rw [e1]
    by_cases hqj : q < j
    · have : rk j q = q := by unfold rk; rw [if_pos hqj]
      rw [this]
    · have : rk j q = q + 1 := by unfold rk; rw [if_neg hqj]
      rw [this]
      by_cases hpn : p + 1 ≤ n
      · rw [col_neg hd hj1 hj (by omega) hpn (by omega) (by omega),
          col_neg hd hj1 hj (by omega) hpn (by omega) (by omega)]
      · rw [show p + 1 = (n : Int) + 1 by omega, row_top hd hW (by omega) (by omega),
          row_top hd hW (by omega) (by omega)]
  -- `T'_{L+1} = T_L`
  have hT' : 0 < T n d' (L + 1) := by
    rw [T_def] at hT ⊢
    have e1 : isum 1 n (dg n d' (L + 1)) = isum 1 n (fun p => dg (n + 1) d L (p + 1)) :=
      isum_congr (fun p hp1 hp2 => by
        have := hent p (p + (L + 1)) hp1 hp2 (by omega)
        show A n d' p (p + (L + 1)) = A (n + 1) d (p + 1) (p + 1 + L)
        rw [this, show p + 1 + L = p + (L + 1) by ring])
    have e2 := isum_shift (lo := 1) (hi := (n : Int)) (dg (n + 1) d L) 1
    have e3 : isum 1 ((n : Int) + 1) (dg (n + 1) d L) =
        dg (n + 1) d L 1 + isum (1 + 1) ((n : Int) + 1) (dg (n + 1) d L) := by
      rw [isum_cons _ (by omega)]
    have e4 : dg (n + 1) d L 1 = 0 := by unfold dg; apply A_out; omega
    push_cast at hT
    omega
  have hbars := bars_of_T_pos hd' (m := n) (k := L + 1) (by omega) (by omega) hT'
  apply H_ge_row hd' hn1 (ace_after hd hdel (by omega) hW) (x := L + 2) (by omega) (by have := hbars.2; omega)
  intro hlo hhi k hk
  rw [show L + 2 - 1 = L + 1 by ring] at hk
  obtain ⟨hk1, hk2⟩ := hk
  have hk1' : 2 * k - (L + 2) ≥ 2 - (L + 2) := by
    by_contra h; rw [isum_of_lt (by omega)] at hk1; omega
  apply hno k
  constructor
  · have hk2' : 2 * k + 1 - (L + 1) ≤ (n : Int) - 1 := by
      by_contra h; rw [isum_of_lt (by omega)] at hk2; omega
    rw [show 2 - (L + 1) = 2 - (L + 2) + 1 by ring, show 2 * k - (L + 1) = 2 * k - (L + 2) + 1 by ring,
      isum_shift]
    have eq1 : isum (2 - (L + 2)) (2 * k - (L + 2)) (dg n d' (L + 2)) =
        isum (2 - (L + 2)) (2 * k - (L + 2)) (fun i => dg (n + 1) d (L + 1) (i + 1)) :=
      isum_congr (fun p hp1 hp2 => by
        have := hent p (p + (L + 2)) (by omega) (by omega) (by omega)
        show A n d' p (p + (L + 2)) = A (n + 1) d (p + 1) (p + 1 + (L + 1))
        rw [this, show p + 1 + (L + 1) = p + (L + 2) by ring])
    rw [eq1] at hk1
    exact hk1
  · have hk2' : 2 * k + 1 - (L + 1) ≤ (n : Int) - 1 := by
      by_contra h; rw [isum_of_lt (by omega)] at hk2; omega
    have e := isum_shift (lo := 2 * k - L) (hi := (n : Int) - 1) (dg (n + 1) d L) 1
    rw [show 2 * k - L + 1 = 2 * k + 1 - L by ring, show (n : Int) - 1 + 1 = n by ring] at e
    rw [e]
    rw [show 2 * k + 1 - (L + 1) = 2 * k - L by ring] at hk2
    have eq2 : isum (2 * k - L) ((n : Int) - 1) (dg n d' (L + 1)) =
        isum (2 * k - L) ((n : Int) - 1) (fun i => dg (n + 1) d L (i + 1)) :=
      isum_congr (fun p hp1 hp2 => by
        have := hent p (p + (L + 1)) (by omega) (by omega) (by omega)
        show A n d' p (p + (L + 1)) = A (n + 1) d (p + 1) (p + 1 + L)
        rw [this, show p + 1 + L = p + (L + 1) by ring])
    rw [eq2] at hk2
    exact hk2

theorem E_2b {n : Nat} {d d' : List Bool} (hd : d ∈ deals (n + 1)) {L : Int} (hL0 : L = 0)
    (hpar : ((n : Int) + 1 + L) % 2 = 0)
    (hW : A (n + 1) d (n + 1) (n + 1) = 1)
    (hT : 0 < T (n + 1) d L) (hT2 : 2 ≤ T (n + 1) d L)
    (hno : ∀ k : Int, ¬ (isum (2 - (L + 1)) (2 * k - (L + 1)) (dg (n + 1) d (L + 1)) < 0 ∧
      isum (2 * k + 1 - L) n (dg (n + 1) d L) < 0))
    {j : Int} (hdel : IsDel n d d' (n + 1) j) (hj : A (n + 1) d n j = -1) : 1 ≤ H n d' := by
  subst hL0
  simp only [zero_add, sub_zero, add_zero] at hno hpar
  have hd' := hdel.mem'
  have hj1 := hdel.j1; have hj2 := hdel.j2
  have hn1 : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    have := (A_bounds 1 d 1 1).1
    have h2 := hdel.j2
    have h3 := hdel.i2
    omega
  have hent : ∀ p q : Int, 1 ≤ p → p ≤ n → q ≤ n → A n d' p q = A (n + 1) d p q := by
    intro p q hp1 hp2 hq
    rw [entry_all hdel]
    have e1 : rk ((n : Int) + 1) p = p := by unfold rk; rw [if_pos (by omega)]
    rw [e1]
    by_cases hqj : q < j
    · have : rk j q = q := by unfold rk; rw [if_pos hqj]
      rw [this]
    · have : rk j q = q + 1 := by unfold rk; rw [if_neg hqj]
      rw [this, col_neg hd hj1 hj hp1 hp2 (by omega) (by omega),
        col_neg hd hj1 hj hp1 hp2 (by omega) (by omega)]
  have hg : ∀ p : Int, 1 ≤ p → p ≤ n → dg n d' 0 p = dg (n + 1) d 0 p := by
    intro p hp1 hp2
    exact hent p (p + 0) hp1 hp2 (by omega)
  -- `T'_0 = T_0 - 1`
  have hT' : 0 < T n d' 0 := by
    rw [T_def] at hT hT2 ⊢
    have e1 : isum 1 n (dg n d' 0) = isum 1 n (dg (n + 1) d 0) := isum_congr (fun p hp1 hp2 => hg p hp1 hp2)
    have e3 : isum 1 ((n : Int) + 1) (dg (n + 1) d 0) =
        isum 1 n (dg (n + 1) d 0) + dg (n + 1) d 0 (n + 1) := by
      rw [isum_snoc _ (by omega), show (n : Int) + 1 - 1 = n by ring]
    have e4 : dg (n + 1) d 0 (n + 1) = 1 := by unfold dg; simpa using hW
    push_cast at hT2
    omega
  have hbars := bars_of_T_pos hd' (m := n) (k := 0) (by omega) (by omega) hT'
  rcases A_pm hd (i := (n : Int)) (j := (n : Int)) (by omega) (by omega) (by omega) (by omega) with
    hq | hq
  · -- West holds the queen: condition W3 transfers
    have hW' : A n d' n n = 1 := by rw [hent n n (by omega) le_rfl le_rfl]; exact hq
    apply H_ge_row hd' hn1 hW' (x := 1) (by omega) (by have := hbars.2; omega)
    intro hlo hhi k hk
    rw [sub_self, sub_zero] at hk
    obtain ⟨hk1, hk2⟩ := hk
    have hk1' : 1 ≤ k := by
      by_contra h; rw [isum_of_lt (by omega)] at hk1; omega
    have hk2' : 2 * k + 1 ≤ (n : Int) - 1 := by
      by_contra h; rw [isum_of_lt (by omega)] at hk2; omega
    have hpar2 := isum_parity (f := dg n d' 0) (lo := 2 * k + 1) (hi := (n : Int) - 1)
      (by omega) (fun r h1 h2 => by
        unfold dg
        exact A_pm hd' (by omega) (by omega) (by omega) (by omega))
    apply hno k
    constructor
    · have : isum (2 - 1) (2 * k - 1) (dg (n + 1) d 1) = isum (2 - 1) (2 * k - 1) (dg n d' 1) :=
        isum_congr (fun p hp1 hp2 => (hent p (p + 1) (by omega) (by omega) (by omega)).symm)
      rw [this]; exact hk1
    · have e1 : isum (2 * k + 1) ((n : Int) - 1) (dg n d' 0) =
          isum (2 * k + 1) ((n : Int) - 1) (dg (n + 1) d 0) :=
        isum_congr (fun p hp1 hp2 => hg p (by omega) (by omega))
      have e2 : isum (2 * k + 1) n (dg (n + 1) d 0) =
          isum (2 * k + 1) ((n : Int) - 1) (dg (n + 1) d 0) + dg (n + 1) d 0 n :=
        isum_snoc _ (by omega)
      have e3 : dg (n + 1) d 0 n = 1 := by unfold dg; simpa using hq
      omega
  · -- East holds the queen: `T'_1 ≥ 0`
    have hn2 : 2 ≤ n := by
      by_contra h
      have hn1' : n = 1 := by omega
      subst hn1'
      have := T_two (M := 1 + 1) (e := d) (by omega)
      have e : (2 : Int) - ((1 + 1 : Nat) : Int) = 0 := by norm_num
      rw [e] at this
      have h1 : A (1 + 1) d (((1 + 1 : Nat) : Int) - 1) 1 = -1 := by
        have : ((1 + 1 : Nat) : Int) - 1 = ((1 : Nat) : Int) := by norm_num
        rw [this]; simpa using hq
      have h2 : A (1 + 1) d ((1 + 1 : Nat) : Int) 2 = 1 := by simpa using hW
      omega
    obtain ⟨k0, hk0⟩ : ∃ k0 : Int, 2 * k0 = (n : Int) - 1 := ⟨((n : Int) - 1) / 2, by omega⟩
    have h1 := hno k0
    rw [show 2 * k0 + 1 = (n : Int) by omega, isum_single] at h1
    have h2 : dg (n + 1) d 0 n = -1 := by unfold dg; simpa using hq
    have hk0' : 0 ≤ isum (2 - 1) (2 * k0 - 1) (dg (n + 1) d 1) := by
      by_contra h
      exact h1 ⟨by omega, by omega⟩
    have hT1 : 0 ≤ T n d' 1 := by
      rw [T_def]
      have e0 : isum 1 n (dg n d' 1) = isum 1 ((n : Int) - 1) (dg n d' 1) + dg n d' 1 n :=
        isum_snoc _ (by omega)
      have e1 : dg n d' 1 n = 0 := by unfold dg; apply A_out; omega
      have e2 : isum 1 ((n : Int) - 1) (dg n d' 1) = isum 1 ((n : Int) - 1) (dg (n + 1) d 1) :=
        isum_congr (fun p hp1 hp2 => by
          exact hent p (p + 1) (by omega) (by omega) (by omega))
      have e3 : isum 1 ((n : Int) - 1) (dg (n + 1) d 1) =
          isum 1 ((n : Int) - 1 - 1) (dg (n + 1) d 1) + dg (n + 1) d 1 ((n : Int) - 1) :=
        isum_snoc _ (by omega)
      have e4 := (dg_bounds (n + 1) d 1 ((n : Int) - 1)).1
      have e5 : (2 : Int) - 1 = 1 := by norm_num
      have hpr := T_parity hd' (k := 1) (by omega) (by omega)
      rw [T_def] at hpr
      rw [e5, show 2 * k0 - 1 = (n : Int) - 1 - 1 by omega] at hk0'
      omega
    have := le_Hlo_of_T_nonneg hd' (k := 1) (by omega) (by omega) hT1
    rcases H_mem n d' with h | h <;> have := Hlo_le_Hhi hd' <;> omega
end CaseIII

theorem CaseIII_W {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1))
    (hne : Hlo (n + 1) d ≠ Hhi (n + 1) d) (hc : ClassIII (n + 1) d)
    (hpar : ((n : Int) + 1 + Hhi (n + 1) d) % 2 = 0) :
    LeadGe n d (F (n + 1) (Hhi (n + 1) d)) := by
  obtain ⟨h1, h2, h3, h4, h5, hW, hL, hW2, hno⟩ := CaseIII.facts hd hne hc
  have hb := CaseIII.W_bound hd hne hc hpar
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ := CaseIII.exists_m hd hL hb hW hW2
  refine ⟨m, by omega, by omega, fun j hj1 hj2 d' hdel => ?_⟩
  unfold payD
  have hpm := CaseIII.A_pm_aux hd hdel (by omega) hm2 hj1 hj2
  by_cases hE : A (n + 1) d m j = 1
  · rw [if_pos hE]
    have := CaseIII.W_b hd hL hb hW h4 hno hm1 hm2 hm3 hm4 hdel
    unfold F
    push_cast
    omega
  · rw [if_neg hE]
    have hE' : A (n + 1) d m j = -1 := by omega
    have := CaseIII.W_a hd hL hb hW h4 hno hm1 hm2 hm3 hm4 hdel hE'
    unfold F
    push_cast
    omega

theorem CaseIII_E {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1))
    (hne : Hlo (n + 1) d ≠ Hhi (n + 1) d) (hc : ClassIII (n + 1) d)
    (hpar : ((n : Int) + 1 + Hlo (n + 1) d) % 2 = 0) :
    SecondGe n d (G (n + 1) (Hhi (n + 1) d)) := by
  obtain ⟨h1, h2, h3, h4, h5, hW, hL, hW2, hno⟩ := CaseIII.facts hd hne hc
  have hb : 2 ≤ (n : Int) + 1 + Hlo (n + 1) d := by omega
  have hn1 : 1 ≤ n := by omega
  have hT2 : 2 ≤ T (n + 1) d (Hlo (n + 1) d) := by
    have := T_parity hd (k := Hlo (n + 1) d) (by push_cast; omega) (by push_cast; omega)
    push_cast at this
    omega
  intro j hj1 hj2
  rcases A_pm hd (i := (n : Int)) (j := j) (by omega) (by push_cast; omega) hj1 (by push_cast; omega) with hq | hq
  · -- West can beat East's card with a card below the ace
    obtain ⟨i0, ⟨hi1, hi2, hi3⟩, himin⟩ := CaseIII.exists_min
      (P := fun i => 1 ≤ i ∧ i ≤ (n : Int) + 1 ∧ A (n + 1) d i j = 1) (b := 1) (z0 := n)
      (fun z hz => hz.1) ⟨by omega, by omega, hq⟩
    have hi0 : i0 ≤ n := himin n ⟨by omega, by omega, hq⟩
    obtain ⟨c, ⟨hc1, hc2, hc3⟩, hcmax⟩ := CaseIII.exists_max
      (P := fun c => j ≤ c ∧ c ≤ (n : Int) + 1 ∧ A (n + 1) d i0 c = 1) (b := (n : Int) + 1)
      (z0 := j) (fun z hz => hz.2.1) ⟨le_rfl, hj2, hi3⟩
    have hB : CaseIII.Blk n d i0 j c :=
      { i1 := hi1, i2 := hi0, j1 := hj1, jc := hc1, c2 := hc2, hij := hi3
        hmin := fun p hp1 hp2 => by
          rcases A_pm hd (i := p) (j := j) hp1 (by push_cast; omega) hj1 (by push_cast; omega) with h | h
          · exact absurd (himin p ⟨hp1, by omega, h⟩) (by omega)
          · exact h
        hic := hc3
        hlast := fun q hq1 hq2 => by
          rcases A_pm hd (i := i0) (j := q) hi1 (by push_cast; omega) (by omega) (by push_cast; omega) with h | h
          · exact absurd (hcmax q ⟨by omega, hq2, h⟩) (by omega)
          · exact h }
    refine ⟨i0, hi1, by omega, fun d' hdel => ?_⟩
    unfold payD
    rw [if_pos hi3]
    have := CaseIII.E_1 hd hL hb hpar hW hT2 hno hB hdel
    unfold G F
    push_cast
    omega
  · by_cases hL0 : Hlo (n + 1) d = 0
    · -- West takes with the ace
      have hrow := CaseIII.row_top hd hW (c := j) hj1 hj2
      refine ⟨n + 1, by omega, by omega, fun d' hdel => ?_⟩
      unfold payD
      rw [if_pos hrow]
      have := CaseIII.E_2b hd hL0 hpar hW h4 hT2 hno hdel hq
      unfold G F
      push_cast
      omega
    · -- West holds up
      have hneg : A (n + 1) d 1 j = -1 := CaseIII.col_neg hd hj1 hq (by omega) (by omega) le_rfl hj2
      refine ⟨1, le_rfl, by omega, fun d' hdel => ?_⟩
      unfold payD
      rw [if_neg (by omega)]
      have := CaseIII.E_2a hd (by omega) hb hW h4 hno hdel hq
      unfold G F
      push_cast
      omega

end W91
end Whist
