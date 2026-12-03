import Whist.Limit.Defs

/-!
# L4, second moment: `E (U_c − D_c)² = E L_c` (`proof/limit.md` §5)

`U_c = D_{c−1}` (every edge of a closed walk is crossed equally often up and down), so
`vis d c = D_{c−1} − D_c` and `L_c = D_c + D_{c−1}`. For two times `r < r'` with
`X_r = X_{r'} = c`, negating the steps `r+1..r'` (reflecting that stretch of the walk about `c`)
is an involution on deals that keeps `X_r`, `X_{r'}` and `ξ_r` and flips `ξ_{r'}`; hence
`Σ_deals ξ_r ξ_{r'} 1[X_r = X_{r'} = c] = 0`, and `Σ_deals (U_c − D_c)² = Σ_deals L_c`.
With Cauchy–Schwarz over `deals × [−ρ, ρ]` this bounds `Q n`.
-/

namespace Whist.Limit.Pairs
open Whist

/-- The `i`-th step of `d` (`+1` beyond the end). -/
def E (d : List Bool) (i : Nat) : Int := stepOf (d.getD i false)

theorem list_range_sum {M : Type} [AddCommMonoid M] (f : Nat → M) :
    ∀ N : Nat, ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i
  | 0 => by simp
  | N + 1 => by rw [List.range_succ, List.map_append, List.sum_append, list_range_sum f N,
      Finset.sum_range_succ]; simp

theorem list_range_filter_length (p : Nat → Prop) [DecidablePred p] :
    ∀ N : Nat, ((List.range N).filter fun i => decide (p i)).length =
      ∑ i ∈ Finset.range N, if p i then 1 else 0
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, list_range_filter_length p N,
      Finset.sum_range_succ]
    by_cases h : p N <;> simp [h]

theorem getD_levelsFrom_zero (s : Int) (d : List Bool) : (levelsFrom s d).getD 0 0 = s := by
  cases d <;> rfl

theorem lev_aux : ∀ (d : List Bool) (s : Int) (k : Nat), k ≤ d.length →
    (levelsFrom s d).getD k 0 = s + ∑ i ∈ Finset.range k, E d i
  | [], s, k, h => by
    have : k = 0 := by simpa using h
    subst this; simp [levelsFrom]
  | x :: xs, s, 0, h => by simp [levelsFrom]
  | x :: xs, s, k + 1, h => by
    have ih := lev_aux xs (s + stepOf x) k (by simpa using h)
    rw [Finset.sum_range_succ']
    simp only [levelsFrom, List.getD_cons_succ, ih, E]
    simp only [List.getD_cons_zero]
    ring

theorem lev_eq (d : List Bool) {k : Nat} (h : k ≤ d.length) :
    lev d k = ∑ i ∈ Finset.range k, E d i := by
  have := lev_aux d 0 k h
  simpa [lev, bridge] using this

theorem psum_eq : ∀ d : List Bool, psum d = ∑ i ∈ Finset.range d.length, E d i
  | [] => by simp [psum]
  | x :: xs => by
    have ih := psum_eq xs
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [psum, List.map_cons, List.sum_cons] at ih ⊢
    simp only [E, List.getD_cons_succ, List.getD_cons_zero] at ih ⊢
    rw [ih]; ring

theorem vis_eq_sum (d : List Bool) (c : Int) :
    vis d c = ∑ r ∈ Finset.range d.length, if lev d (r + 1) = c then E d r else 0 := by
  unfold vis
  rw [list_range_sum]; rfl

theorem L_eq_sum (d : List Bool) (c : Int) :
    L d c = ∑ r ∈ Finset.range d.length, if lev d (r + 1) = c then 1 else 0 := by
  unfold L
  exact list_range_filter_length (fun r => lev d (r + 1) = c) _

/-! ## Crossing counts -/

def visF (s : Int) (d : List Bool) (c : Int) : Int :=
  ∑ r ∈ Finset.range d.length, if (levelsFrom s d).getD (r + 1) 0 = c then E d r else 0

def LF (s : Int) (d : List Bool) (c : Int) : Int :=
  ∑ r ∈ Finset.range d.length, if (levelsFrom s d).getD (r + 1) 0 = c then 1 else 0

theorem visF_cons (s : Int) (x : Bool) (xs : List Bool) (c : Int) :
    visF s (x :: xs) c = (if s + stepOf x = c then stepOf x else 0) + visF (s + stepOf x) xs c := by
  unfold visF
  rw [List.length_cons, Finset.sum_range_succ', add_comm]
  congr 1
  simp only [Nat.zero_add, levelsFrom, List.getD_cons_succ, E, List.getD_cons_zero, getD_levelsFrom_zero]

theorem LF_cons (s : Int) (x : Bool) (xs : List Bool) (c : Int) :
    LF s (x :: xs) c = (if s + stepOf x = c then 1 else 0) + LF (s + stepOf x) xs c := by
  unfold LF
  rw [List.length_cons, Finset.sum_range_succ', add_comm]
  congr 1
  simp only [levelsFrom, List.getD_cons_succ, getD_levelsFrom_zero]

theorem visF_formula : ∀ (d : List Bool) (s c : Int),
    visF s d c = ((downFrom s d).count (c - 1) : Int) - (downFrom s d).count c
      + (if s < c ∧ c ≤ s + d.count false - d.count true then 1 else 0)
      - (if s + d.count false - d.count true < c ∧ c ≤ s then 1 else 0)
  | [], s, c => by
    simp [visF, downFrom]
  | x :: xs, s, c => by
    have ih := visF_formula xs (s + stepOf x) c
    rw [visF_cons, ih]
    cases x <;> simp [stepOf, downFrom, List.count_cons, ← Int.sub_eq_add_neg] <;>
      split_ifs <;> omega

theorem LF_formula : ∀ (d : List Bool) (s c : Int),
    LF s d c = ((downFrom s d).count (c - 1) : Int) + (downFrom s d).count c
      + (if s < c ∧ c ≤ s + d.count false - d.count true then 1 else 0)
      - (if s + d.count false - d.count true < c ∧ c ≤ s then 1 else 0)
  | [], s, c => by
    simp [LF, downFrom]
  | x :: xs, s, c => by
    have ih := LF_formula xs (s + stepOf x) c
    rw [LF_cons, ih]
    cases x <;> simp [stepOf, downFrom, List.count_cons, ← Int.sub_eq_add_neg] <;>
      split_ifs <;> omega


/-! ## `U_c = D_{c-1}` -/

theorem vis_eq' {n : Nat} {d : List Bool} (hd : d ∈ deals n) (c : Int) :
    vis d c = (D d (c - 1) : Int) - D d c := by
  have h := visF_formula d 0 c
  have hc : d.count false = n := count_false_of_mem_deals hd
  have ht := (mem_deals.1 hd).2
  have h0 : vis d c = visF 0 d c := by rw [vis_eq_sum]; rfl
  rw [h0, h, hc, ht]
  simp [D, downLevels]

theorem L_eq' {n : Nat} {d : List Bool} (hd : d ∈ deals n) (c : Int) :
    L d c = D d c + D d (c - 1) := by
  have h := LF_formula d 0 c
  have hc : d.count false = n := count_false_of_mem_deals hd
  have ht := (mem_deals.1 hd).2
  have h0 : (L d c : Int) = LF 0 d c := by rw [L_eq_sum]; unfold LF; push_cast; rfl
  rw [hc, ht] at h
  simp only [D, downLevels]
  have : (L d c : Int) = ((downFrom 0 d).count c : Int) + (downFrom 0 d).count (c - 1) := by
    rw [h0, h]; simp; omega
  omega

theorem length_levelsFrom (s : Int) : ∀ d : List Bool, (levelsFrom s d).length = d.length + 1
  | [] => rfl
  | x :: xs => by simp [levelsFrom, length_levelsFrom (s + stepOf x) xs]

theorem lev_mem (d : List Bool) {r : Nat} (hr : r < d.length) : lev d (r + 1) ∈ bridge d := by
  have hl : r + 1 < (bridge d).length := by
    rw [bridge, length_levelsFrom]; omega
  unfold lev
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  exact List.getElem_mem hl

theorem abs_E (d : List Bool) (i : Nat) : |E d i| = 1 := by
  unfold E; cases d.getD i false <;> simp [stepOf]

theorem E_mul_self (d : List Bool) (i : Nat) : E d i * E d i = 1 := by
  unfold E; cases d.getD i false <;> simp [stepOf]

theorem list_sum_comm {α β : Type} (l : List α) (s : Finset β) (g : β → α → Nat) :
    (l.map fun c => ∑ r ∈ s, g r c).sum = ∑ r ∈ s, (l.map fun c => g r c).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← Finset.sum_add_distrib]

theorem list_sum_ite {l : List Int} (hl : l.Nodup) {a : Int} (ha : a ∈ l) :
    (l.map fun c => if a = c then 1 else 0).sum = 1 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | h
    · have : (l.map fun c => if a = c then 1 else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
        have : a ≠ c := fun h => hl.1 (h ▸ hc)
        simp [this]
      simp [this]
    · have : a ≠ b := fun h => hl.1 (h ▸ ‹a ∈ l›)
      simp [this, ih hl.2 h]

theorem nodup_intRange (lo hi : Int) : (intRange lo hi).Nodup := by
  unfold intRange
  apply List.Nodup.map _ (List.nodup_range)
  intro x y h; simpa using h

/-! ## The involution -/

/-- Negate the entries `r+1, …, r'` of `d` (0-indexed). -/
def negS (r r' : Nat) (d : List Bool) : List Bool :=
  d.mapIdx fun i x => if r + 1 ≤ i ∧ i ≤ r' then !x else x

theorem length_negS (r r' : Nat) (d : List Bool) : (negS r r' d).length = d.length := by
  simp [negS]

theorem E_negS (r r' : Nat) (d : List Bool) {i : Nat} (hi : i < d.length) :
    E (negS r r' d) i = if r + 1 ≤ i ∧ i ≤ r' then -E d i else E d i := by
  unfold E negS
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_mapIdx,
    List.getElem?_eq_getElem hi]
  simp only [Option.map_some, Option.getD_some]
  generalize d[i] = b
  split_ifs <;> cases b <;> simp [stepOf]

theorem negS_negS (r r' : Nat) (d : List Bool) : negS r r' (negS r r' d) = d := by
  apply List.ext_getElem (by simp [negS])
  intro i h1 h2
  simp only [negS, List.getElem_mapIdx]
  split_ifs <;> simp

/-- Prefix sums of the steps. -/
def S (d : List Bool) (k : Nat) : Int := ∑ i ∈ Finset.range k, E d i

theorem S_negS_le {r r' : Nat} {d : List Bool} {k : Nat} (hk : k ≤ r + 1) (hkN : k ≤ d.length) :
    S (negS r r' d) k = S d k := by
  unfold S
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.1 hi
  rw [E_negS r r' d (by omega), if_neg (by omega)]

theorem S_negS_ge {r r' : Nat} {d : List Bool} {k : Nat} (hrr : r < r') (hk : r' + 1 ≤ k)
    (hkN : k ≤ d.length) :
    S (negS r r' d) k = S d k - 2 * (S d (r' + 1) - S d (r + 1)) := by
  have key : ∀ f : Nat → Int, ∑ i ∈ Finset.range k, f i =
      ∑ i ∈ Finset.range (r + 1), f i + ∑ i ∈ Finset.Ico (r + 1) (r' + 1), f i +
        ∑ i ∈ Finset.Ico (r' + 1) k, f i := by
    intro f
    rw [Finset.sum_range_add_sum_Ico _ (by omega : r + 1 ≤ r' + 1), Finset.sum_range_add_sum_Ico _ hk]
  have h1 := Finset.sum_range_add_sum_Ico (E d) (by omega : r + 1 ≤ r' + 1)
  have e1 : ∑ i ∈ Finset.range (r + 1), E (negS r r' d) i = ∑ i ∈ Finset.range (r + 1), E d i := by
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.1 hi
    rw [E_negS r r' d (by omega), if_neg (by omega)]
  have e2 : ∑ i ∈ Finset.Ico (r + 1) (r' + 1), E (negS r r' d) i =
      -∑ i ∈ Finset.Ico (r + 1) (r' + 1), E d i := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_Ico.1 hi
    rw [E_negS r r' d (by omega), if_pos (by omega)]
  have e3 : ∑ i ∈ Finset.Ico (r' + 1) k, E (negS r r' d) i = ∑ i ∈ Finset.Ico (r' + 1) k, E d i := by
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_Ico.1 hi
    rw [E_negS r r' d (by omega), if_neg (by omega)]
  unfold S
  rw [key (fun i => E (negS r r' d) i), key (fun i => E d i), e1, e2, e3]
  linarith

theorem psum_count : ∀ d : List Bool, psum d = (d.count false : Int) - d.count true
  | [] => by simp [psum]
  | x :: xs => by
    have ih := psum_count xs
    cases x <;> simp [psum, stepOf, List.count_cons] at ih ⊢ <;> omega

/-- The summand: `1[X_{r+1} = c] ξ_{r+1}`. -/
def a (c : Int) (d : List Bool) (r : Nat) : Int := if lev d (r + 1) = c then E d r else 0

def phi (c : Int) (r r' : Nat) (d : List Bool) : List Bool :=
  if lev d (r + 1) = c ∧ lev d (r' + 1) = c then negS r r' d else d

theorem negS_lev {r r' : Nat} {c : Int} {d : List Bool} (hrr : r < r') (hr' : r' < d.length)
    (h1 : lev d (r + 1) = c) (h2 : lev d (r' + 1) = c) :
    lev (negS r r' d) (r + 1) = c ∧ lev (negS r r' d) (r' + 1) = c := by
  have l1 : lev d (r + 1) = S d (r + 1) := lev_eq d (by omega)
  have l2 : lev d (r' + 1) = S d (r' + 1) := lev_eq d (by omega)
  have len := length_negS r r' d
  have m1 : lev (negS r r' d) (r + 1) = S (negS r r' d) (r + 1) := lev_eq _ (by omega)
  have m2 : lev (negS r r' d) (r' + 1) = S (negS r r' d) (r' + 1) := lev_eq _ (by omega)
  have s1 := S_negS_le (r := r) (r' := r') (d := d) (k := r + 1) le_rfl (by omega)
  have s2 := S_negS_ge (r := r) (r' := r') (d := d) (k := r' + 1) hrr le_rfl (by omega)
  constructor <;> omega

theorem negS_mem {n r r' : Nat} {c : Int} {d : List Bool} (hd : d ∈ deals n) (hrr : r < r')
    (hr' : r' < d.length) (h1 : lev d (r + 1) = c) (h2 : lev d (r' + 1) = c) :
    negS r r' d ∈ deals n := by
  have hlen := (mem_deals.1 hd).1
  have hc := (mem_deals.1 hd).2
  have hcf := count_false_of_mem_deals hd
  rw [mem_deals]
  refine ⟨by rw [length_negS]; exact hlen, ?_⟩
  have p0 : S d d.length = 0 := by
    have : psum d = 0 := by rw [psum_count, hc, hcf]; simp
    rw [← this, psum_eq]; rfl
  have l1 : lev d (r + 1) = S d (r + 1) := lev_eq d (by omega)
  have l2 : lev d (r' + 1) = S d (r' + 1) := lev_eq d (by omega)
  have s2 := S_negS_ge (r := r) (r' := r') (d := d) (k := d.length) hrr (by omega) le_rfl
  have p1 : psum (negS r r' d) = 0 := by
    rw [psum_eq, length_negS]
    show S (negS r r' d) d.length = 0
    omega
  rw [psum_count] at p1
  have := count_true_add_count_false (negS r r' d)
  rw [length_negS] at this
  omega

theorem key (n : Nat) (c : Int) {r r' : Nat} (hrr : r < r') (hr' : r' < 2 * n) :
    ∑ d ∈ (deals n).toFinset, a c d r * a c d r' = 0 := by
  have hlen : ∀ d ∈ (deals n).toFinset, d.length = 2 * n :=
    fun d hd => (mem_deals.1 (List.mem_toFinset.1 hd)).1
  apply Finset.sum_involution (fun d _ => phi c r r' d)
  · intro d hd
    have hl := hlen d hd
    by_cases h : lev d (r + 1) = c ∧ lev d (r' + 1) = c
    · have hn := negS_lev hrr (by omega) h.1 h.2
      have e1 : E (negS r r' d) r = E d r := by
        rw [E_negS r r' d (by omega), if_neg (by omega)]
      have e2 : E (negS r r' d) r' = -E d r' := by
        rw [E_negS r r' d (by omega), if_pos (by omega)]
      simp only [phi, if_pos h, a, if_pos h.1, if_pos h.2, if_pos hn.1, if_pos hn.2, e1, e2]
      ring
    · have : a c d r * a c d r' = 0 := by
        by_cases h1 : lev d (r + 1) = c
        · have h2 : ¬ lev d (r' + 1) = c := fun h2 => h ⟨h1, h2⟩
          simp [a, h2]
        · simp [a, h1]
      simp only [phi, if_neg h, this, add_zero]
  · intro d hd hne
    have hl := hlen d hd
    by_cases h : lev d (r + 1) = c ∧ lev d (r' + 1) = c
    · simp only [phi, if_pos h]
      intro heq
      have e2 : E (negS r r' d) r' = -E d r' := by
        rw [E_negS r r' d (by omega), if_pos (by omega)]
      rw [heq] at e2
      have := E_mul_self d r'
      nlinarith
    · exfalso; apply hne
      by_cases h1 : lev d (r + 1) = c
      · have h2 : ¬ lev d (r' + 1) = c := fun h2 => h ⟨h1, h2⟩
        simp [a, h2]
      · simp [a, h1]
  · intro d hd
    have hl := hlen d hd
    have hd' := List.mem_toFinset.1 hd
    by_cases h : lev d (r + 1) = c ∧ lev d (r' + 1) = c
    · simp only [phi, if_pos h]
      exact List.mem_toFinset.2 (negS_mem hd' hrr (by omega) h.1 h.2)
    · simp only [phi, if_neg h]; exact hd
  · intro d hd
    have hl := hlen d hd
    by_cases h : lev d (r + 1) = c ∧ lev d (r' + 1) = c
    · have hn := negS_lev hrr (by omega) h.1 h.2
      simp only [phi, if_pos h, if_pos hn, negS_negS]
    · simp only [phi, if_neg h]

end Whist.Limit.Pairs

namespace Whist.Limit
open Whist Pairs

variable {n : Nat} {d : List Bool}

theorem vis_eq (hd : d ∈ deals n) (c : Int) : vis d c = (D d (c - 1) : Int) - D d c :=
  vis_eq' hd c

theorem L_eq (hd : d ∈ deals n) (c : Int) : L d c = D d c + D d (c - 1) := L_eq' hd c

theorem L_eq_zero (d : List Bool) {c : Int} (h : c < pathMin d ∨ pathMax d < c) : L d c = 0 := by
  rw [L_eq_sum]
  apply Finset.sum_eq_zero
  intro r hr
  have hm := lev_mem d (Finset.mem_range.1 hr)
  have h1 := pathMin_le hm
  have h2 := le_pathMax hm
  exact ite_eq_right_iff.2 (fun h' => by omega)

theorem natAbs_vis_le_L (d : List Bool) (c : Int) : (vis d c).natAbs ≤ L d c := by
  have h1 : ((vis d c).natAbs : Int) ≤ (L d c : Int) := by
    rw [Int.natCast_natAbs, vis_eq_sum]
    calc |∑ r ∈ Finset.range d.length, if lev d (r + 1) = c then E d r else 0|
        ≤ ∑ r ∈ Finset.range d.length, |if lev d (r + 1) = c then E d r else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range d.length, (if lev d (r + 1) = c then (1 : Int) else 0) := by
          apply Finset.sum_le_sum
          intro r _
          split_ifs
          · rw [abs_E]
          · simp
      _ = (L d c : Int) := by rw [L_eq_sum]; push_cast; rfl
  omega

theorem sum_L (hd : d ∈ deals n) : ((intRange (-n) n).map fun c => L d c).sum = 2 * n := by
  have hlen : d.length = 2 * n := (mem_deals.1 hd).1
  simp_rw [L_eq_sum]
  rw [list_sum_comm]
  have : ∀ r ∈ Finset.range d.length,
      ((intRange (-n) n).map fun c => if lev d (r + 1) = c then 1 else 0).sum = 1 := by
    intro r hr
    apply list_sum_ite (nodup_intRange _ _)
    have hm := lev_mem d (Finset.mem_range.1 hr)
    have h1 := pathMin_le hm
    have h2 := le_pathMax hm
    have h3 := pathMin_ge hd
    have h4 := pathMax_le hd
    rw [mem_intRange]; omega
  rw [Finset.sum_congr rfl this]
  simp [hlen]

/-- **The involution:** `Σ_deals (U_c − D_c)² = Σ_deals L_c`. -/
theorem sum_vis_sq (n : Nat) (c : Int) :
    ((deals n).map fun d => vis d c ^ 2).sum = ((deals n).map fun d => (L d c : Int)).sum := by
  rw [← List.sum_toFinset _ (nodup_deals n), ← List.sum_toFinset _ (nodup_deals n)]
  have hlen : ∀ d ∈ (deals n).toFinset, d.length = 2 * n :=
    fun d hd => (mem_deals.1 (List.mem_toFinset.1 hd)).1
  calc ∑ d ∈ (deals n).toFinset, vis d c ^ 2
      = ∑ d ∈ (deals n).toFinset, ∑ r ∈ Finset.range (2 * n), ∑ r' ∈ Finset.range (2 * n),
          a c d r * a c d r' := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [vis_eq_sum, hlen d hd, sq, Finset.sum_mul_sum]; rfl
    _ = ∑ r ∈ Finset.range (2 * n), ∑ d ∈ (deals n).toFinset, ∑ r' ∈ Finset.range (2 * n),
          a c d r * a c d r' := Finset.sum_comm
    _ = ∑ r ∈ Finset.range (2 * n), ∑ r' ∈ Finset.range (2 * n), ∑ d ∈ (deals n).toFinset,
          a c d r * a c d r' := Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
    _ = ∑ r ∈ Finset.range (2 * n), ∑ d ∈ (deals n).toFinset, a c d r * a c d r := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.sum_eq_single r]
        · intro r' hr' hne
          rcases lt_or_gt_of_ne hne with h | h
          · have := key n c h (Finset.mem_range.1 hr)
            rw [← this]
            exact Finset.sum_congr rfl (fun d _ => mul_comm _ _)
          · exact key n c h (Finset.mem_range.1 hr')
        · intro h; exact absurd hr h
    _ = ∑ d ∈ (deals n).toFinset, ∑ r ∈ Finset.range (2 * n), a c d r * a c d r :=
        Finset.sum_comm
    _ = ∑ d ∈ (deals n).toFinset, (L d c : Int) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [L_eq_sum, hlen d hd]
        push_cast
        apply Finset.sum_congr rfl
        intro r _
        unfold a
        split_ifs
        · exact E_mul_self d r
        · simp

theorem list_sum_Icc (f : Int → Nat) (lo hi : Int) :
    ((intRange lo hi).map f).sum = ∑ c ∈ Finset.Icc lo hi, f c := by
  rw [← List.sum_toFinset _ (nodup_intRange lo hi)]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext c; simp [mem_intRange]

theorem list_sum_ite_const {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] (k : Nat) :
    (l.map fun x => if p x then k else 0).sum = k * (l.filter fun x => decide (p x)).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : p x <;> simp [h, ih, List.filter_cons] <;> ring

theorem sum_L_Icc (hd : d ∈ deals n) : ∑ c ∈ Finset.Icc (-(n : Int)) n, L d c = 2 * n := by
  rw [← list_sum_Icc]; exact sum_L hd

theorem visAbs_le {ρ : Nat} (hd : d ∈ deals n) :
    visAbs n d ≤ ∑ c ∈ Finset.Icc (-(ρ : Int)) ρ, (vis d c).natAbs +
      (if (ρ : Int) < hstar d then 2 * n else 0) := by
  have hv : visAbs n d = ∑ c ∈ Finset.Icc (-(n : Int)) n, (vis d c).natAbs := list_sum_Icc _ _ _
  split_ifs with h
  · have : visAbs n d ≤ 2 * n := by
      rw [hv, ← sum_L_Icc hd]
      exact Finset.sum_le_sum (fun c _ => natAbs_vis_le_L d c)
    omega
  · rw [hv]
    have h' : hstar d ≤ ρ := by omega
    refine le_trans (Finset.sum_le_sum_of_ne_zero ?_) (Nat.le_add_right _ _)
    intro c _ hne
    rw [Finset.mem_Icc]
    by_contra hcon
    apply hne
    have h1 := L_eq_zero d (c := c) (by unfold hstar at h'; omega)
    have h2 := natAbs_vis_le_L d c
    omega

theorem sum_Ioo_L_le (hd : d ∈ deals n) (ρ : Nat) :
    ∑ c ∈ Finset.Icc (-(ρ : Int)) ρ, L d c ≤ 2 * n := by
  rw [← sum_L_Icc hd]
  refine Finset.sum_le_sum_of_ne_zero ?_
  intro c _ hne
  rw [Finset.mem_Icc]
  by_contra hcon
  apply hne
  have := pathMin_ge hd
  have := pathMax_le hd
  exact L_eq_zero d (by omega)

/-- **L4 bound on `Q`:** `Q ≤ C(2n,n) √(2n(2ρ+1)) + 2n · #{H* > ρ}`. -/
theorem Q_le (n ρ : Nat) :
    (Q n : ℝ) ≤ (deals n).length * Real.sqrt (2 * n * (2 * ρ + 1)) +
      2 * n * dealCount n (fun d => decide ((ρ : Int) < hstar d)) := by
  set I := Finset.Icc (-(ρ : Int)) ρ with hI
  set S := (deals n).toFinset with hS
  have hmem : ∀ d ∈ deals n, d ∈ S := fun d hd => List.mem_toFinset.2 hd
  have hQ : Q n ≤ (∑ d ∈ S, ∑ c ∈ I, (vis d c).natAbs) +
      2 * n * dealCount n (fun d => decide ((ρ : Int) < hstar d)) := by
    have h1 : Q n ≤ ((deals n).map fun d => (∑ c ∈ I, (vis d c).natAbs) +
        (if (ρ : Int) < hstar d then 2 * n else 0)).sum :=
      List.sum_le_sum (fun d hd => visAbs_le hd)
    rw [List.sum_map_add, list_sum_ite_const] at h1
    have h3 : ((deals n).map fun d => ∑ c ∈ I, (vis d c).natAbs).sum =
        ∑ d ∈ S, ∑ c ∈ I, (vis d c).natAbs := (List.sum_toFinset _ (nodup_deals n)).symm
    unfold dealCount
    omega
  have hB : (((∑ d ∈ S, ∑ c ∈ I, (vis d c).natAbs : ℕ)) : ℝ) ≤
      (deals n).length * Real.sqrt (2 * n * (2 * ρ + 1)) := by
    have hC : S.card = (deals n).length := List.toFinset_card_of_nodup (nodup_deals n)
    have hcard : (S ×ˢ I).card = (deals n).length * (2 * ρ + 1) := by
      rw [Finset.card_product, hC, hI, Int.card_Icc]
      congr 1; omega
    have hcs := sq_sum_le_card_mul_sum_sq (s := S ×ˢ I)
      (f := fun x : List Bool × Int => ((vis x.1 x.2).natAbs : ℤ))
    simp only [Finset.sum_product, Int.natAbs_sq, hcard] at hcs
    have hsq : ∑ d ∈ S, ∑ c ∈ I, vis d c ^ 2 ≤ ((deals n).length : ℤ) * (2 * n) := by
      have e1 : ∀ c, ∑ d ∈ S, vis d c ^ 2 = ∑ d ∈ S, (L d c : Int) := by
        intro c
        rw [hS, List.sum_toFinset _ (nodup_deals n), List.sum_toFinset _ (nodup_deals n)]
        exact sum_vis_sq n c
      calc ∑ d ∈ S, ∑ c ∈ I, vis d c ^ 2 = ∑ c ∈ I, ∑ d ∈ S, vis d c ^ 2 := Finset.sum_comm
        _ = ∑ c ∈ I, ∑ d ∈ S, (L d c : Int) := Finset.sum_congr rfl (fun c _ => e1 c)
        _ = ∑ d ∈ S, ∑ c ∈ I, (L d c : Int) := Finset.sum_comm
        _ ≤ ∑ d ∈ S, ((2 * n : ℕ) : ℤ) := by
          apply Finset.sum_le_sum
          intro d hd
          have := sum_Ioo_L_le (List.mem_toFinset.1 hd) ρ
          exact_mod_cast this
        _ = ((deals n).length : ℤ) * (2 * n) := by
          rw [Finset.sum_const, hC]; simp
    have hZ : ((∑ d ∈ S, ∑ c ∈ I, (vis d c).natAbs : ℕ) : ℤ) ^ 2 ≤
        (((deals n).length : ℤ) ^ 2) * (2 * n * (2 * ρ + 1)) := by
      simp only [Nat.cast_sum]
      have h0 : (0 : ℤ) ≤ ((deals n).length : ℤ) * (2 * ρ + 1) := by positivity
      calc (∑ d ∈ S, ∑ c ∈ I, ((vis d c).natAbs : ℤ)) ^ 2
          ≤ (((deals n).length * (2 * ρ + 1) : ℕ) : ℤ) * ∑ d ∈ S, ∑ c ∈ I, vis d c ^ 2 := by
            exact_mod_cast hcs
        _ ≤ (((deals n).length * (2 * ρ + 1) : ℕ) : ℤ) * (((deals n).length : ℤ) * (2 * n)) := by
            apply mul_le_mul_of_nonneg_left hsq
            positivity
        _ = (((deals n).length : ℤ) ^ 2) * (2 * n * (2 * ρ + 1)) := by push_cast; ring
    have hR : (((∑ d ∈ S, ∑ c ∈ I, (vis d c).natAbs : ℕ)) : ℝ) ^ 2 ≤
        (((deals n).length : ℝ) ^ 2) * (2 * n * (2 * ρ + 1)) := by
      exact_mod_cast hZ
    have h1 := Real.abs_le_sqrt hR
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] at h1
    exact le_trans (le_abs_self _) h1
  have hQR : (Q n : ℝ) ≤ (((∑ d ∈ S, ∑ c ∈ I, (vis d c).natAbs : ℕ)) : ℝ) +
      2 * n * dealCount n (fun d => decide ((ρ : Int) < hstar d)) := by
    exact_mod_cast hQ
  linarith

end Whist.Limit

