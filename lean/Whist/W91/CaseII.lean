import Whist.W91.Lib

/-!
# Theorem 9.1, Case II (Wästlund §9.3): West secures `H̄`

`CaseII_W`: West on lead, `n + 1 ≡ H̄ (mod 2)`. `CaseII_E`: East on lead, `n + 1 ≡ H̲ (mod 2)`.
In the other parities the `H̄` target equals the `H̲` one, which `P82` covers.
-/

namespace Whist
namespace W91
namespace CaseII

/-! ### Sums -/

theorem sumFrom_congr {f g : Int → Int} : ∀ {lo : Int} {c : Nat},
    (∀ x, lo ≤ x → x < lo + c → f x = g x) → sumFrom f lo c = sumFrom g lo c
  | _, 0, _ => rfl
  | lo, c + 1, h => by
    simp only [sumFrom]
    rw [h lo le_rfl (by omega), sumFrom_congr (fun x h1 h2 => h x (by omega) (by omega))]

theorem sumFrom_mono {f g : Int → Int} : ∀ {lo : Int} {c : Nat},
    (∀ x, lo ≤ x → x < lo + c → f x ≤ g x) → sumFrom f lo c ≤ sumFrom g lo c
  | _, 0, _ => le_rfl
  | lo, c + 1, h => by
    simp only [sumFrom]
    have h1 := h lo le_rfl (by omega)
    have h2 := sumFrom_mono (f := f) (g := g) (lo := lo + 1) (c := c)
      (fun x h1 h2 => h x (by omega) (by omega))
    omega

theorem sumFrom_const {f : Int → Int} : ∀ {lo : Int} {c : Nat},
    (∀ x, lo ≤ x → x < lo + c → f x = 1) → sumFrom f lo c = c
  | _, 0, _ => rfl
  | lo, c + 1, h => by
    simp only [sumFrom]
    have h1 := h lo le_rfl (by omega)
    have h2 := sumFrom_const (f := f) (lo := lo + 1) (c := c)
      (fun x h1 h2 => h x (by omega) (by omega))
    rw [h1, h2]; push_cast; ring

theorem isum_congr {lo hi : Int} {f g : Int → Int} (h : ∀ x, lo ≤ x → x ≤ hi → f x = g x) :
    isum lo hi f = isum lo hi g := by
  unfold isum
  exact sumFrom_congr (fun x h1 h2 => h x h1 (by omega))

theorem isum_mono {lo hi : Int} {f g : Int → Int} (h : ∀ x, lo ≤ x → x ≤ hi → f x ≤ g x) :
    isum lo hi f ≤ isum lo hi g := by
  unfold isum
  exact sumFrom_mono (fun x h1 h2 => h x h1 (by omega))

theorem isum_const_one {lo hi : Int} {f : Int → Int} (h0 : lo ≤ hi + 1)
    (h : ∀ x, lo ≤ x → x ≤ hi → f x = 1) : isum lo hi f = hi + 1 - lo := by
  unfold isum
  rw [sumFrom_const (fun x h1 h2 => h x h1 (by omega))]; omega

theorem isum_split {lo m hi : Int} (f : Int → Int) (h1 : lo ≤ m + 1) (h2 : m ≤ hi) :
    isum lo hi f = isum lo m f + isum (m + 1) hi f := by
  unfold isum
  rw [show (hi + 1 - lo).toNat = (m + 1 - lo).toNat + (hi + 1 - (m + 1)).toNat by omega,
    sumFrom_add]
  congr 2
  omega

theorem isum_single (m : Int) (f : Int → Int) : isum m m f = f m := by
  unfold isum
  rw [show (m + 1 - m).toNat = 1 by omega]
  simp [sumFrom]

theorem isum_shift {lo hi : Int} (s : Int) (f : Int → Int) :
    isum (lo + s) (hi + s) f = isum lo hi (fun x => f (x + s)) := by
  unfold isum
  rw [show hi + s + 1 - (lo + s) = hi + 1 - lo by ring]
  exact sumFrom_shift f s lo _

theorem isum_first {lo hi : Int} (f : Int → Int) (h : lo ≤ hi) :
    isum lo hi f = f lo + isum (lo + 1) hi f := by
  rw [isum_split (m := lo) f (by omega) h, isum_single]

theorem isum_last {lo hi : Int} (f : Int → Int) (h : lo ≤ hi) :
    isum lo hi f = isum lo (hi - 1) f + f hi := by
  rw [isum_split (m := hi - 1) f (by omega) (by omega)]
  rw [show hi - 1 + 1 = hi by ring, isum_single]

theorem isum_zero {lo hi : Int} {f : Int → Int} (h : ∀ x, lo ≤ x → x ≤ hi → f x = 0) :
    isum lo hi f = 0 := by
  unfold isum
  exact sumFrom_eq_zero (fun x h1 h2 => h x h1 (by omega))

/-- Dropping leading zero terms. -/
theorem isum_trunc {lo hi a : Int} (f : Int → Int) (h1 : lo ≤ a) (h2 : a ≤ hi + 1)
    (hz : ∀ x, lo ≤ x → x < a → f x = 0) : isum lo hi f = isum a hi f := by
  rw [isum_split (m := a - 1) f (by omega) (by omega), show a - 1 + 1 = a by ring,
    isum_zero (f := f) (hi := a - 1) (fun x h1 h2 => hz x h1 (by omega))]
  ring

/-- Re-indexing a window through the row map `p ↦ p + [p ≥ i]`. -/
theorem isum_hat (g : Int → Int) {i a b : Int} (ha : a ≤ b + 1) (hi : i ≤ b + 1) :
    isum a b (fun p => g (if p < i then p else p + 1)) = isum a (b + 1) g - g (max i a) := by
  by_cases hia : i ≤ a
  · have e1 : isum a b (fun p => g (if p < i then p else p + 1)) = isum a b (fun p => g (p + 1)) :=
      isum_congr (fun x h1 h2 => by simp [show ¬ x < i by omega])
    rw [e1, show max i a = a by omega]
    have := isum_shift (lo := a) (hi := b) 1 g
    rw [← this, isum_first g (by omega : a ≤ b + 1)]
    ring
  · have e1 : isum a b (fun p => g (if p < i then p else p + 1)) =
        isum a (i - 1) g + isum i b (fun p => g (p + 1)) := by
      rw [isum_split (m := i - 1) _ (by omega) (by omega), show i - 1 + 1 = i by ring]
      congr 1
      · exact isum_congr (fun x h1 h2 => by simp [show x < i by omega])
      · exact isum_congr (fun x h1 h2 => by simp [show ¬ x < i by omega])
    rw [e1, show max i a = i by omega]
    have := isum_shift (lo := i) (hi := b) 1 g
    rw [← this]
    have s1 := isum_split (lo := a) (m := i - 1) (hi := b + 1) g (by omega) (by omega)
    have s2 := isum_first (lo := i) (hi := b + 1) g (by omega)
    rw [show i - 1 + 1 = i by ring] at s1
    omega

/-! ### Matrix helpers -/

/-- The `e`-diagonal entry in row `r`. -/
def g (m : Nat) (d : List Bool) (e r : Int) : Int := A m d r (r + e)

theorem S_row {m : Nat} {d : List Bool} (k : Int) :
    isum 2 (m - 1 + k) (fun c => A m d (c - k) c) = isum (2 - k) (m - 1) (g m d k) := by
  have := isum_shift (lo := 2 - k) (hi := (m : Int) - 1) k (fun c => A m d (c - k) c)
  rw [show 2 - k + k = 2 by ring, show (m : Int) - 1 + k = m - 1 + k by ring] at this
  rw [this]
  exact isum_congr (fun x _ _ => by simp [g])

theorem T_win {m : Nat} {d : List Bool} {k : Int} (hk0 : k ≤ 0) (hkm : -(m : Int) ≤ k) :
    T m d k = isum (1 - k) m (g m d k) := by
  unfold T
  exact isum_trunc _ (by omega) (by omega) (fun x h1 h2 => A_out (by omega))

theorem A_ge_col {m : Nat} {d : List Bool} (hd : d ∈ deals m) {r c1 c2 : Int} (hr1 : 1 ≤ r)
    (hr2 : r ≤ m) (hc1 : 1 ≤ c1) (h12 : c1 ≤ c2) (hc2 : c2 ≤ m) :
    A m d r c2 ≤ A m d r c1 := by
  have h1 := A_pm hd hr1 hr2 hc1 (by omega : c1 ≤ m)
  have h2 := A_pm hd hr1 hr2 (by omega : 1 ≤ c2) hc2
  rcases h2 with h2 | h2
  · have := A_mono hd hr1 le_rfl hr2 hc1 h12 hc2 h2
    omega
  · omega

theorem A_ge_row {m : Nat} {d : List Bool} (hd : d ∈ deals m) {r1 r2 c : Int} (h1 : 1 ≤ r1)
    (h12 : r1 ≤ r2) (h2 : r2 ≤ m) (hc1 : 1 ≤ c) (hc2 : c ≤ m) :
    A m d r1 c ≤ A m d r2 c := by
  have a1 := A_pm hd h1 (by omega : r1 ≤ m) hc1 hc2
  have a2 := A_pm hd (by omega : 1 ≤ r2) h2 hc1 hc2
  rcases a1 with a1 | a1
  · have := A_mono hd h1 h12 h2 hc1 le_rfl hc2 a1
    omega
  · omega

theorem entry_all {n : Nat} {d d' : List Bool} {i j : Int} (h : IsDel n d d' i j) {p : Int}
    (hp1 : 1 ≤ p) (hp2 : p ≤ n) (q : Int) :
    A n d' p q = A (n + 1) d (if p < i then p else p + 1) (if q < j then q else q + 1) := by
  by_cases hq : 1 ≤ q ∧ q ≤ n
  · exact h.entry p q hp1 hp2 hq.1 hq.2
  · rw [A_out (by omega)]
    symm
    apply A_out
    have := h.j2; have := h.j1
    split_ifs <;> omega

/-- West's ace beats everything. -/
theorem ace_ge {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1))
    (hace : A (n + 1) d (n + 1) (n + 1) = 1) {c : Int} (h1 : 1 ≤ c) (h2 : c ≤ n + 1) :
    A (n + 1) d (n + 1) c = 1 :=
  A_mono hd (by omega) le_rfl (by omega) h1 h2 (by omega) hace

/-! ### Pointwise comparison of `d'` with `d` -/

/-- Same diagonal: `A'_{p,p+k} ≥ A_{p̂,p̂+k}`, `p̂ = p + [p ≥ i]`. -/
theorem pw_same {n : Nat} {d d' : List Bool} (hd : d ∈ deals (n + 1)) {i j : Int}
    (h : IsDel n d d' i j) {k p : Int} (hp1 : 1 ≤ p) (hpn : p ≤ n) (hpk : 1 ≤ p + k)
    (hc : p < i → j ≤ p + k → p + k ≤ n + 1 → A (n + 1) d p (p + k) = -1) :
    g (n + 1) d k (if p < i then p else p + 1) ≤ A n d' p (p + k) := by
  rw [entry_all h hp1 hpn]
  unfold g
  have hj2 := h.j2
  have hj1 := h.j1
  by_cases hpi : p < i <;> by_cases hq : p + k < j <;> simp only [hpi, hq, ↓reduceIte]
  · exact le_of_eq rfl
  · have b1 := (A_bounds (n + 1) d p (p + k + 1)).1
    by_cases hq2 : p + k ≤ n + 1
    · have := hc hpi (by omega) hq2
      omega
    · rw [A_out (by omega), A_out (by omega)]
  · have := A_ge_col hd (r := p + 1) (c1 := p + k) (c2 := p + 1 + k) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    rw [show p + 1 + k = p + k + 1 by ring]
    rw [show p + 1 + k = p + k + 1 by ring] at this
    exact this
  · rw [show p + 1 + k = p + k + 1 by ring]

/-- Next diagonal: `A'_{p,p+k} ≥ A_{p̂,p̂+k+1}` (needs `k + 1 ≤ 0` to stay inside the matrix). -/
theorem pw_next {n : Nat} {d d' : List Bool} (hd : d ∈ deals (n + 1)) {i j : Int}
    (h : IsDel n d d' i j) {k e p : Int} (hp1 : 1 ≤ p) (hpn : p ≤ n) (hpk : 1 ≤ p + k)
    (hk : k + 1 ≤ 0) (he : e = k + 1) :
    g (n + 1) d e (if p < i then p else p + 1) ≤ A n d' p (p + k) := by
  subst he
  rw [entry_all h hp1 hpn]
  unfold g
  have hj2 := h.j2
  have hj1 := h.j1
  apply A_ge_col hd <;> split_ifs <;> omega

/-- East's column `j` is only beaten by the ace: the case `i = 1`, previous diagonal. -/
theorem pw_prev {n : Nat} {d d' : List Bool} (hd : d ∈ deals (n + 1)) {j : Int}
    (h : IsDel n d d' 1 j) {k e p : Int} (hp1 : 1 ≤ p) (hpn : p ≤ n) (hpk : 1 ≤ p + k)
    (hk : k ≤ 0 ∨ p + 1 ≤ n) (hk1 : k ≤ 1) (he : e = k - 1) (hace : A (n + 1) d (n + 1) (n + 1) = 1)
    (hB : ∀ r : Int, 1 ≤ r → r ≤ n → A (n + 1) d r j = -1) :
    g (n + 1) d e (if p < 1 then p else p + 1) ≤ A n d' p (p + k) := by
  subst he
  rw [entry_all h hp1 hpn]
  unfold g
  have hj2 := h.j2
  have hj1 := h.j1
  have hp : ¬ p < 1 := by omega
  simp only [hp, ↓reduceIte]
  rw [show p + 1 + (k - 1) = p + k by ring]
  by_cases hq : p + k < j
  · simp only [hq, ↓reduceIte]; exact le_rfl
  · simp only [hq, ↓reduceIte]
    have b1 := (A_bounds (n + 1) d (p + 1) (p + k + 1)).1
    by_cases hpn' : p + 1 ≤ n
    · have h1 := hB (p + 1) (by omega) hpn'
      have h2 := A_pm hd (by omega : 1 ≤ p + 1) (by omega : p + 1 ≤ n + 1) (by omega : 1 ≤ p + k)
        (by omega : p + k ≤ n + 1)
      rcases h2 with h2 | h2
      · have := A_mono hd (by omega : 1 ≤ p + 1) le_rfl (by omega : p + 1 ≤ n + 1)
          (by omega : 1 ≤ j) (by omega : j ≤ p + k) (by omega : p + k ≤ n + 1) h2
        omega
      · omega
    · have := ace_ge hd hace (c := p + k + 1) (by omega) (by omega)
      have e : p + 1 = n + 1 := by omega
      rw [e, this]
      exact (A_bounds (n + 1) d (n + 1) (p + k)).2

/-- A `-1` entry forces `-1` entries up and to the right. -/
theorem neg_prop {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1)) {i j p q : Int}
    (hp1 : 1 ≤ p) (hpi : p ≤ i) (hi : i ≤ n + 1) (hj : 1 ≤ j) (hjq : j ≤ q) (hq : q ≤ n + 1)
    (hA : A (n + 1) d i j = -1) : A (n + 1) d p q = -1 := by
  rcases A_pm hd hp1 (by omega : p ≤ n + 1) (by omega : 1 ≤ q) hq with h | h
  · have := A_mono hd hp1 hpi hi hj hjq hq h
    omega
  · exact h

/-- The window comparison (engine). -/
theorem engine {n : Nat} {d d' : List Bool} {i j : Int} (_h : IsDel n d d' i j) {k e a b : Int}
    (hab : a ≤ b + 1) (hib : i ≤ b + 1)
    (hP : ∀ p, a ≤ p → p ≤ b → g (n + 1) d e (if p < i then p else p + 1) ≤ g n d' k p) :
    isum a (b + 1) (g (n + 1) d e) - g (n + 1) d e (max i a) ≤ isum a b (g n d' k) := by
  have := isum_hat (g (n + 1) d e) hab hib
  rw [← this]
  exact isum_mono hP

/-! ### The data of a class II deal -/

structure CII (n : Nat) (d : List Bool) (l : Int) : Prop where
  hd : d ∈ deals (n + 1)
  l0 : l ≤ 0
  S : 0 < isum (2 - l) n (g (n + 1) d l)
  ace : A (n + 1) d (n + 1) (n + 1) = 1

namespace CII
variable {n : Nat} {d : List Bool} {l : Int}

theorem two_le (c : CII n d l) : 2 - l ≤ n := by
  by_contra h
  have := c.S
  rw [isum_of_lt (by omega)] at this
  omega

theorem g_last (c : CII n d l) : g (n + 1) d l (n + 1) = 1 := by
  have := c.two_le
  have := c.l0
  unfold g
  exact ace_ge c.hd c.ace (by omega) (by omega)

theorem B1 (c : CII n d l) : isum (1 - l) (n + 1) (g (n + 1) d l) =
    A (n + 1) d (1 - l) 1 + isum (2 - l) n (g (n + 1) d l) + 1 := by
  have := c.two_le
  rw [isum_first _ (by omega : 1 - l ≤ (n : Int) + 1), show 1 - l + 1 = 2 - l by ring,
    isum_last _ (by omega : 2 - l ≤ (n : Int) + 1), show (n : Int) + 1 - 1 = n by ring, c.g_last]
  unfold g
  rw [show 1 - l + l = 1 by ring]
  ring

theorem B2 (c : CII n d l) : isum (2 - l) (n + 1) (g (n + 1) d l) =
    isum (2 - l) n (g (n + 1) d l) + 1 := by
  have := c.two_le
  rw [isum_last _ (by omega : 2 - l ≤ (n : Int) + 1), show (n : Int) + 1 - 1 = n by ring, c.g_last]

theorem B4 (c : CII n d l) : isum (2 - l) n (g (n + 1) d l) =
    g (n + 1) d l (2 - l) + isum (3 - l) n (g (n + 1) d l) := by
  have := c.two_le
  rw [isum_first _ this, show 2 - l + 1 = 3 - l by ring]

theorem g_le (_c : CII n d l) (r : Int) : g (n + 1) d l r ≤ 1 := (A_bounds _ _ _ _).2

theorem g_ge (_c : CII n d l) (r : Int) : -1 ≤ g (n + 1) d l r := (A_bounds _ _ _ _).1

end CII

/-! ### `H`-level lower bounds -/

theorem Hlo_le_H {n : Nat} {d : List Bool} (hd : d ∈ deals n) : Hlo n d ≤ H n d := by
  have := Hlo_le_Hhi hd
  unfold H
  split_ifs <;> omega

theorem ge_H_of_T_nonneg {n : Nat} {d : List Bool} (hd : d ∈ deals n) {k : Int}
    (h1 : -(n : Int) < k) (h2 : k < n) (hT : 0 ≤ T n d k) : k ≤ H n d :=
  (le_Hlo_of_T_nonneg hd h1 h2 hT).trans (Hlo_le_H hd)

theorem ge_H_of_T_pos {n : Nat} {d : List Bool} (hd : d ∈ deals n) (hea : eastAce n d = false)
    {k : Int} (h1 : -(n : Int) < k) (h2 : k < n) (hT : 0 < T n d k)
    (hX : 0 < k ∨ 0 < isum (2 - k) (n - 1) (g n d k) ∨ (n : Int) + k ≤ 3) :
    k + 1 ≤ H n d := by
  have hlo := le_Hlo_of_T_nonneg hd h1 h2 hT.le
  have hb := Hlo_le_Hhi hd
  by_cases hk : k + 1 ≤ Hlo n d
  · exact hk.trans (Hlo_le_H hd)
  have hlo_eq : Hlo n d = k := by omega
  have hne : Hlo n d ≠ Hhi n d := by
    intro h
    have := T_Hlo_eq_zero hd h (by omega) (by omega)
    rw [hlo_eq] at this; omega
  have hhi : Hhi n d = k + 1 := by omega
  have hnot : (condW1 n d && condW2 n d && condW3 n d) = false := by
    rcases hX with h | h | h
    · have : condW1 n d = false := by simp [condW1, hlo_eq]; omega
      simp [this]
    · have : condW2 n d = false := by
        simp only [condW2, hlo_eq]
        rw [S_row] at *
        simpa using h
      simp [this]
    · have : condW3 n d = false := by
        simp only [condW3, List.any_eq_false, decide_eq_true_eq, Bool.and_eq_true, not_and,
          decide_eq_true_eq, hlo_eq]
        intro m hm hm1
        have hm0 : 1 ≤ m := by
          simp only [intRange, List.mem_map, List.mem_range] at hm
          obtain ⟨t, _, rfl⟩ := hm
          omega
        rw [isum_of_lt (by omega)]
        omega
      simp [this]
  unfold H
  simp [hea, hnot, hhi]
  split_ifs <;> omega

/-! ### Bundles: the `H`-level bound for `d'` in each subcase -/

theorem CII.hn {n : Nat} {d : List Bool} {l : Int} (c : CII n d l) : 2 ≤ n := by
  have := c.two_le
  have := c.l0
  omega

theorem eastAce_d' {n : Nat} {d d' : List Bool} {l i j : Int} (c : CII n d l)
    (h : IsDel n d d' i j) (hin : i ≤ n) : eastAce n d' = false := by
  have hn := c.hn
  have hj2 := h.j2
  by_contra hcon
  have ht : eastAce n d' = true := by simpa using hcon
  have h1 := (eastAce_iff h.mem' (by omega)).1 ht
  rw [h.entry n n (by omega) le_rfl (by omega) le_rfl] at h1
  simp only [show ¬ (n : Int) < i by omega, ↓reduceIte] at h1
  have key : A (n + 1) d (n + 1) (if (n : Int) < j then (n : Int) else (n : Int) + 1) = 1 := by
    split_ifs <;> exact ace_ge c.hd c.ace (by omega) (by omega)
  omega

theorem g_def {m : Nat} {d : List Bool} {e r : Int} : g m d e r = A m d r (r + e) := rfl

section bundles
variable {n : Nat} {d d' : List Bool} {l i j : Int}

theorem bundle_WA (c : CII n d l) (h : IsDel n d d' i j) (hi1 : 2 - l ≤ i) (hin : i ≤ n)
    (hneg : A (n + 1) d i (i + l) = -1) (hj : A (n + 1) d i j = -1) : l + 1 ≤ H n d' := by
  have h2 := c.two_le
  have h0 := c.l0
  have hd := c.hd
  have hS := c.S
  have hc : ∀ p, 1 ≤ p → p < i → j ≤ p + l → p + l ≤ n + 1 → A (n + 1) d p (p + l) = -1 :=
    fun p hp1 hpi hjp hpl => neg_prop hd hp1 hpi.le (by omega) h.j1 hjp hpl hj
  have hgi : g (n + 1) d l i = -1 := hneg
  have hea := eastAce_d' c h hin
  have hmax : ∀ a : Int, a ≤ i → max i a = i := fun a ha => max_eq_left ha
  refine ge_H_of_T_pos h.mem' hea (k := l) (by omega) (by omega) ?_ (Or.inr (Or.inl ?_))
  · rw [T_win h0 (by omega)]
    have e := engine h (k := l) (e := l) (a := 1 - l) (b := n) (by omega) (by omega)
      (fun p hp1 hp2 => pw_same hd h (by omega) hp2 (by omega)
        (fun hpi hjp hpl => hc p (by omega) hpi hjp hpl))
    rw [hmax _ (by omega), hgi, c.B1] at e
    have := (A_bounds (n + 1) d (1 - l) 1).1
    omega
  · have e := engine h (k := l) (e := l) (a := 2 - l) (b := n - 1) (by omega) (by omega)
      (fun p hp1 hp2 => pw_same hd h (by omega) (by omega) (by omega)
        (fun hpi hjp hpl => hc p (by omega) hpi hjp hpl))
    rw [show (n : Int) - 1 + 1 = n by ring, hmax _ (by omega), hgi] at e
    omega

theorem bundle_WB (c : CII n d l) (h : IsDel n d d' i j) (hi1 : 2 - l ≤ i) (hin : i ≤ n)
    (hneg : A (n + 1) d i (i + l) = -1) : l ≤ H n d' := by
  have h2 := c.two_le
  have h0 := c.l0
  have hd := c.hd
  have hS := c.S
  have hgi : g (n + 1) d l i = -1 := hneg
  have hea := eastAce_d' c h hin
  have := ge_H_of_T_pos h.mem' hea (k := l - 1) (by omega) (by omega) ?_ ?_
  · omega
  · rw [T_win (by omega) (by omega), show (1 : Int) - (l - 1) = 2 - l by ring]
    have e := engine h (k := l - 1) (e := l) (a := 2 - l) (b := n) (by omega) (by omega)
      (fun p hp1 hp2 => pw_next hd h (by omega) hp2 (by omega) (by omega) (by omega))
    rw [max_eq_left (by omega), hgi, c.B2] at e
    omega
  · by_cases hdeg : (n : Int) + (l - 1) ≤ 3
    · exact Or.inr (Or.inr hdeg)
    · refine Or.inr (Or.inl ?_)
      have e := engine h (k := l - 1) (e := l) (a := 3 - l) (b := n - 1) (by omega) (by omega)
        (fun p hp1 hp2 => pw_next hd h (by omega) (by omega) (by omega) (by omega) (by omega))
      rw [show (n : Int) - 1 + 1 = n by ring] at e
      rw [show (2 : Int) - (l - 1) = 3 - l by ring]
      have b4 := c.B4
      have g1 := c.g_le (2 - l)
      have g2 := c.g_le (3 - l)
      by_cases hi3 : 3 - l ≤ i
      · rw [max_eq_left hi3, hgi] at e
        omega
      · have hi2 : i = 2 - l := by omega
        rw [max_eq_right (by omega)] at e
        have : g (n + 1) d l (2 - l) = -1 := by rw [← hi2]; exact hgi
        omega

theorem T_one (c : CII n d l) (h : IsDel n d d' 1 j) : 0 < T n d' l := by
  have h2 := c.two_le
  have h0 := c.l0
  rw [T_win h0 (by omega)]
  have e := engine h (k := l) (e := l) (a := 1 - l) (b := n) (by omega) (by omega)
    (fun p hp1 hp2 => pw_same c.hd h (by omega) hp2 (by omega) (fun hpi _ _ => by omega))
  rw [max_eq_right (by omega), c.B1] at e
  have : g (n + 1) d l (1 - l) = A (n + 1) d (1 - l) 1 := by
    rw [g_def, show 1 - l + l = 1 by ring]
  rw [this] at e
  have hS := c.S
  omega

theorem bundle_WD (c : CII n d l) (h : IsDel n d d' 1 j) : l ≤ H n d' := by
  have h2 := c.two_le
  have h0 := c.l0
  exact ge_H_of_T_nonneg h.mem' (by omega) (by omega) (T_one c h).le

theorem bundle_WC (c : CII n d l) (h : IsDel n d d' 1 j)
    (hnone : ∀ r, 2 - l ≤ r → r ≤ n + 1 → A (n + 1) d r (r + l) ≠ -1) :
    l + 1 ≤ H n d' := by
  have h2 := c.two_le
  have h0 := c.l0
  have hd := c.hd
  have hea := eastAce_d' c h (by omega)
  refine ge_H_of_T_pos h.mem' hea (k := l) (by omega) (by omega) (T_one c h) ?_
  by_cases hdeg : (n : Int) + l ≤ 3
  · exact Or.inr (Or.inr hdeg)
  · refine Or.inr (Or.inl ?_)
    have e := engine h (k := l) (e := l) (a := 2 - l) (b := n - 1) (by omega) (by omega)
      (fun p hp1 hp2 => pw_same hd h (by omega) (by omega) (by omega) (fun hpi _ _ => by omega))
    rw [show (n : Int) - 1 + 1 = n by ring, max_eq_right (by omega), c.B4] at e
    have hone : ∀ x, 3 - l ≤ x → x ≤ n → g (n + 1) d l x = 1 := by
      intro x hx1 hx2
      have := hnone x (by omega) (by omega)
      rcases A_pm hd (by omega : 1 ≤ x) (by omega : x ≤ n + 1) (by omega : 1 ≤ x + l)
        (by omega : x + l ≤ n + 1) with h | h
      · exact h
      · exact absurd h this
    have := isum_const_one (lo := 3 - l) (hi := n) (by omega) hone
    omega

theorem bundle_EA (c : CII n d l) (h : IsDel n d d' i j) (hS2 : 2 ≤ isum (2 - l) n (g (n + 1) d l))
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hmin : ∀ p, 1 ≤ p → p < i → A (n + 1) d p j = -1) :
    l + 1 ≤ H n d' := by
  have h2 := c.two_le
  have h0 := c.l0
  have hd := c.hd
  have hc : ∀ p, 1 ≤ p → p < i → j ≤ p + l → p + l ≤ n + 1 → A (n + 1) d p (p + l) = -1 :=
    fun p hp1 hpi hjp hpl => neg_prop hd hp1 le_rfl (by omega) h.j1 hjp hpl (hmin p hp1 hpi)
  have hea := eastAce_d' c h hin
  refine ge_H_of_T_pos h.mem' hea (k := l) (by omega) (by omega) ?_ (Or.inr (Or.inl ?_))
  · rw [T_win h0 (by omega)]
    have e := engine h (k := l) (e := l) (a := 1 - l) (b := n) (by omega) (by omega)
      (fun p hp1 hp2 => pw_same hd h (by omega) hp2 (by omega)
        (fun hpi hjp hpl => hc p (by omega) hpi hjp hpl))
    rw [c.B1] at e
    have := (A_bounds (n + 1) d (1 - l) 1).1
    have := c.g_le (max i (1 - l))
    omega
  · have e := engine h (k := l) (e := l) (a := 2 - l) (b := n - 1) (by omega) (by omega)
      (fun p hp1 hp2 => pw_same hd h (by omega) (by omega) (by omega)
        (fun hpi hjp hpl => hc p (by omega) hpi hjp hpl))
    rw [show (n : Int) - 1 + 1 = n by ring] at e
    have := c.g_le (max i (2 - l))
    omega

theorem bundle_EB (c : CII n d l) (h : IsDel n d d' 1 j) (hl : l < 0)
    (hB : ∀ r : Int, 1 ≤ r → r ≤ n → A (n + 1) d r j = -1) : l + 2 ≤ H n d' := by
  have h2 := c.two_le
  have h0 := c.l0
  have hd := c.hd
  have hS := c.S
  have hea := eastAce_d' c h (by omega)
  have := ge_H_of_T_pos h.mem' hea (k := l + 1) (by omega) (by omega) ?_ ?_
  · omega
  · rw [T_win (by omega) (by omega), show (1 : Int) - (l + 1) = -l by ring]
    have e := engine h (k := l + 1) (e := l) (a := -l) (b := n) (by omega) (by omega)
      (fun p hp1 hp2 => pw_prev hd h (by omega) hp2 (by omega) (Or.inl (by omega)) (by omega)
        (by omega) c.ace hB)
    rw [max_eq_right (by omega), isum_first _ (by omega : -l ≤ (n : Int) + 1),
      show -l + 1 = 1 - l by ring, c.B1] at e
    have := (A_bounds (n + 1) d (1 - l) 1).1
    omega
  · by_cases hdeg : (n : Int) + (l + 1) ≤ 3
    · exact Or.inr (Or.inr hdeg)
    · refine Or.inr (Or.inl ?_)
      have e := engine h (k := l + 1) (e := l) (a := 1 - l) (b := n - 1) (by omega) (by omega)
        (fun p hp1 hp2 => pw_prev hd h (by omega) (by omega) (by omega) (Or.inl (by omega))
          (by omega) (by omega) c.ace hB)
      rw [show (n : Int) - 1 + 1 = n by ring, max_eq_right (by omega),
        isum_first _ (by omega : 1 - l ≤ (n : Int)), show 1 - l + 1 = 2 - l by ring] at e
      rw [show (2 : Int) - (l + 1) = 1 - l by ring]
      omega

theorem bundle_EB0 (c : CII n d l) (h : IsDel n d d' 1 j) (hl : l = 0)
    (hB : ∀ r : Int, 1 ≤ r → r ≤ n → A (n + 1) d r j = -1) : l + 2 ≤ H n d' := by
  have h2 := c.two_le
  have hd := c.hd
  have hS := c.S
  rw [show (2 : Int) - l = 2 by omega] at hS
  have hea := eastAce_d' c h (by omega)
  have := ge_H_of_T_pos h.mem' hea (k := 1) (by omega) (by omega) ?_ (Or.inl (by omega))
  · omega
  · have hT : T n d' 1 = isum 1 n (g n d' 1) := rfl
    rw [hT, isum_last _ (by omega : 1 ≤ (n : Int)), show g n d' 1 n = 0 from A_out (by omega)]
    have e := engine h (k := 1) (e := l) (a := 1) (b := n - 1) (by omega) (by omega)
      (fun p hp1 hp2 => pw_prev hd h (by omega) (by omega) (by omega) (Or.inr (by omega))
        (by omega) (by omega) c.ace hB)
    rw [show (n : Int) - 1 + 1 = n by ring, max_eq_right (by omega),
      isum_first _ (by omega : 1 ≤ (n : Int)), show (1 : Int) + 1 = 2 by ring] at e
    omega

end bundles

/-! ### Assembly -/

theorem mkCII {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1))
    (hne : Hlo (n + 1) d ≠ Hhi (n + 1) d) (hc : ClassII (n + 1) d) :
    CII n d (Hlo (n + 1) d) ∧ Hhi (n + 1) d = Hlo (n + 1) d + 1 := by
  obtain ⟨hea, h1, h2⟩ := hc
  have hsp := Hbars_split hd hne
  refine ⟨⟨hd, ?_, ?_, ?_⟩, hsp.1⟩
  · simpa [condW1] using h1
  · have h2' : 0 < isum 2 (((n + 1 : Nat) : Int) - 1 + Hlo (n + 1) d)
        (fun i => A (n + 1) d (i - Hlo (n + 1) d) i) := by
      simpa [condW2] using h2
    rw [S_row, show ((n + 1 : Nat) : Int) - 1 = n by push_cast; ring] at h2'
    exact h2'
  · have h3 : eastAce (n + 1) d ≠ true := by simp [hea]
    have h4 := mt (eastAce_iff hd (by omega)).2 h3
    have h5 := A_pm hd (i := ((n + 1 : Nat) : Int)) (j := ((n + 1 : Nat) : Int))
      (by push_cast; omega) (by omega) (by push_cast; omega) (by omega)
    push_cast at h4 h5
    rcases h5 with h5 | h5
    · exact h5
    · exact absurd h5 (by simpa using h4)

/-- East-leads case: `S` is even, hence at least `2`. -/
theorem S_two {n : Nat} {d : List Bool} {l : Int} (c : CII n d l)
    (hpar : ((n : Int) + 1 + l) % 2 = 0) : 2 ≤ isum (2 - l) n (g (n + 1) d l) := by
  have h2 := c.two_le
  have h0 := c.l0
  have hS := c.S
  have hT := T_parity c.hd (k := l) (by push_cast; omega) (by push_cast; omega)
  rw [T_win (by omega) (by push_cast; omega)] at hT
  push_cast at hT
  rw [c.B1] at hT
  have := A_pm c.hd (i := 1 - l) (j := 1) (by omega) (by omega) le_rfl (by omega)
  omega

theorem exists_min_row {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1)) {j : Int}
    (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1)
    (hex : ∃ p : Int, 1 ≤ p ∧ p ≤ n ∧ A (n + 1) d p j = 1) :
    ∃ i : Int, 1 ≤ i ∧ i ≤ n ∧ A (n + 1) d i j = 1 ∧
      ∀ p, 1 ≤ p → p < i → A (n + 1) d p j = -1 := by
  classical
  have hex' : ∃ m : Nat, 1 ≤ (m : Int) ∧ (m : Int) ≤ n ∧ A (n + 1) d (m : Int) j = 1 := by
    obtain ⟨p, h1, h2, h3⟩ := hex
    exact ⟨p.toNat, by omega, by omega, by rwa [Int.toNat_of_nonneg (by omega)]⟩
  have hs := Nat.find_spec hex'
  refine ⟨(Nat.find hex' : Int), hs.1, hs.2.1, hs.2.2, fun p hp1 hpi => ?_⟩
  have hlt : p.toNat < Nat.find hex' := by omega
  have hm := Nat.find_min hex' hlt
  rw [Int.toNat_of_nonneg (by omega)] at hm
  rcases A_pm hd hp1 (by omega) hj1 hj2 with h | h
  · exact absurd ⟨hp1, by omega, h⟩ hm
  · exact h

end CaseII

theorem CaseII_W {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1))
    (hne : Hlo (n + 1) d ≠ Hhi (n + 1) d) (hc : ClassII (n + 1) d)
    (hpar : ((n : Int) + 1 + Hhi (n + 1) d) % 2 = 0) :
    LeadGe n d (F (n + 1) (Hhi (n + 1) d)) := by
  obtain ⟨c, hh⟩ := CaseII.mkCII hd hne hc
  generalize Hlo (n + 1) d = l at c hh
  rw [hh] at hpar ⊢
  have h2 := c.two_le
  have h0 := c.l0
  by_cases hneg : ∃ i : Int, 2 - l ≤ i ∧ i ≤ n + 1 ∧ A (n + 1) d i (i + l) = -1
  · obtain ⟨i, hi1, hi2, hAi⟩ := hneg
    have hin : i ≤ n := by
      by_contra hcon
      have e : i = n + 1 := by omega
      subst e
      have := CaseII.ace_ge c.hd c.ace (c := (n + 1 : Int) + l) (by omega) (by omega)
      omega
    refine ⟨i, by omega, by omega, fun j hj1 hj2 d' hdel => ?_⟩
    unfold payD
    rcases A_pm hd (by omega : 1 ≤ i) (by omega : i ≤ ((n + 1 : Nat) : Int)) hj1
      (by omega : j ≤ ((n + 1 : Nat) : Int)) with hw | hw
    · simp only [hw, ↓reduceIte]
      have := CaseII.bundle_WB c hdel hi1 hin hAi
      unfold F
      omega
    · have hw' : ¬ A (n + 1) d i j = 1 := by omega
      simp only [hw', ↓reduceIte]
      have := CaseII.bundle_WA c hdel hi1 hin hAi hw
      unfold F
      omega
  · push Not at hneg
    have hnone : ∀ r, 2 - l ≤ r → r ≤ n + 1 → A (n + 1) d r (r + l) ≠ -1 :=
      fun r h1 h2 => hneg r h1 h2
    refine ⟨1, le_rfl, by omega, fun j hj1 hj2 d' hdel => ?_⟩
    unfold payD
    rcases A_pm hd (by omega : 1 ≤ (1 : Int)) (by omega : (1 : Int) ≤ ((n + 1 : Nat) : Int)) hj1
      (by omega : j ≤ ((n + 1 : Nat) : Int)) with hw | hw
    · simp only [hw, ↓reduceIte]
      have := CaseII.bundle_WD c hdel
      unfold F
      omega
    · have hw' : ¬ A (n + 1) d 1 j = 1 := by omega
      simp only [hw', ↓reduceIte]
      have := CaseII.bundle_WC c hdel hnone
      unfold F
      omega

theorem CaseII_E {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1))
    (hne : Hlo (n + 1) d ≠ Hhi (n + 1) d) (hc : ClassII (n + 1) d)
    (hpar : ((n : Int) + 1 + Hlo (n + 1) d) % 2 = 0) :
    SecondGe n d (G (n + 1) (Hhi (n + 1) d)) := by
  obtain ⟨c, hh⟩ := CaseII.mkCII hd hne hc
  generalize Hlo (n + 1) d = l at c hh hpar
  rw [hh]
  have h2 := c.two_le
  have h0 := c.l0
  have hS2 := CaseII.S_two c hpar
  intro j hj1 hj2
  by_cases hex : ∃ p : Int, 1 ≤ p ∧ p ≤ n ∧ A (n + 1) d p j = 1
  · obtain ⟨i, hi1, hin, hw, hmin⟩ := CaseII.exists_min_row hd hj1 hj2 hex
    refine ⟨i, hi1, by omega, fun d' hdel => ?_⟩
    unfold payD
    simp only [hw, ↓reduceIte]
    have := CaseII.bundle_EA c hdel hS2 hi1 hin hmin
    unfold G F
    omega
  · push Not at hex
    have hB : ∀ r : Int, 1 ≤ r → r ≤ n → A (n + 1) d r j = -1 := by
      intro r h1 h2'
      rcases A_pm hd (by omega : 1 ≤ r) (by omega : r ≤ ((n + 1 : Nat) : Int)) hj1
        (by omega : j ≤ ((n + 1 : Nat) : Int)) with h | h
      · exact absurd h (hex r h1 h2')
      · exact h
    refine ⟨1, le_rfl, by omega, fun d' hdel => ?_⟩
    unfold payD
    simp only [show ¬ A (n + 1) d 1 j = 1 by have := hB 1 le_rfl (by omega); omega, ↓reduceIte]
    have : l + 2 ≤ H n d' := by
      rcases lt_or_eq_of_le h0 with hl | hl
      · exact CaseII.bundle_EB c hdel hl hB
      · exact CaseII.bundle_EB0 c hdel hl hB
    unfold G F
    omega

end W91
end Whist
