import Whist.Limit.Rot

/-!
# L3 + L4: the generic term (`proof/limit.md` (3a), §5)

Averaging over the `2n` rotations `ρ_{r+1}` and grouping by the level `c = X_{r+1}`:
`(−1)^{𝐇(Y) + a(Y)} = (−1)^{G(c) − c} ξ_{r+1}`, so
`Σ_r (−1)^{n + 𝐇 + a}(ρ_{r+1} ξ) = Σ_c (−1)^{n + G(c) − c} (U_c − D_c)`.
-/

namespace Whist.Limit
open Whist

variable {n : Nat} {d : List Bool}

namespace Generic

theorem sum_swap {α β : Type} (l : List α) (m : List β) (h : α → β → Int) :
    (l.map fun a => (m.map fun b => h a b).sum).sum =
      (m.map fun b => (l.map fun a => h a b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← List.sum_map_add]

theorem sum_ite_eq {l : List Int} (hl : l.Nodup) {a : Int} (ha : a ∈ l) (x : Int) :
    (l.map fun c => if a = c then x else 0).sum = x := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | h
    · have : (l.map fun c => if a = c then x else 0).sum = 0 := by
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

theorem abs_sum_le (l : List Int) : |l.sum| ≤ (l.map fun x => |x|).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    calc |a + l.sum| ≤ |a| + |l.sum| := abs_add_le _ _
      _ ≤ _ := by linarith

theorem term_eq (hd : d ∈ deals n) {r : Nat} (hr : r < 2 * n) :
    ((n + median n (rot (r + 1) d) + aceW n (rot (r + 1) d) : Int).negOnePow : Int) =
      ((n + G n d (lev d (r + 1)) - lev d (r + 1) : Int).negOnePow : Int) *
        stepOf (d.getD r false) := by
  rw [median_rot hd (by omega), aceW_rot hd hr]
  cases h : d.getD r false
  · simp [stepOf]
    congr 1; ring_nf
  · simp [stepOf]
    have : (n + (G n d (lev d (r + 1)) - lev d (r + 1)) + 1 : Int) =
        (n + G n d (lev d (r + 1)) - lev d (r + 1)) + 1 := by ring
    rw [this, Int.negOnePow_succ]
    simp

end Generic

theorem rot_sign_sum (hd : d ∈ deals n) :
    ((List.range (2 * n)).map fun r =>
        ((n + median n (rot (r + 1) d) + aceW n (rot (r + 1) d) : Int).negOnePow : Int)).sum =
      ((intRange (-n) n).map fun c => ((n + G n d c - c : Int).negOnePow : Int) * vis d c).sum := by
  have hlen : d.length = 2 * n := (mem_deals.1 hd).1
  have h1 := pathMin_ge hd
  have h2 := pathMax_le hd
  have hmem : ∀ r, lev d (r + 1) ∈ intRange (-n) n := fun r => by
    rw [mem_intRange]
    have := pathMin_le_lev d (r + 1)
    have := lev_le_pathMax d (r + 1)
    omega
  have hL : ((List.range (2 * n)).map fun r =>
        ((n + median n (rot (r + 1) d) + aceW n (rot (r + 1) d) : Int).negOnePow : Int)) =
      (List.range (2 * n)).map fun r =>
        ((intRange (-n) n).map fun c => if lev d (r + 1) = c then
          ((n + G n d c - c : Int).negOnePow : Int) * stepOf (d.getD r false) else 0).sum := by
    apply List.map_congr_left
    intro r hr
    rw [List.mem_range] at hr
    rw [Generic.term_eq hd hr]
    have := Generic.sum_ite_eq (Generic.nodup_intRange (-n) n) (hmem r)
      (((n + G n d (lev d (r + 1)) - lev d (r + 1) : Int).negOnePow : Int) *
        stepOf (d.getD r false))
    rw [← this]
    congr 1
    apply List.map_congr_left
    intro c _
    by_cases h : lev d (r + 1) = c
    · subst h; simp
    · simp [h]
  rw [hL, ← Generic.sum_swap (intRange (-n) n) (List.range (2 * n))]
  congr 1
  apply List.map_congr_left
  intro c _
  rw [vis, hlen, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro r _
  split_ifs <;> simp

/-- **L4, first half:** `2n |Σ_deals (−1)^{n+𝐇+a}| ≤ Q n`. -/
theorem gen_bound (n : Nat) :
    (2 * n : Int) * |((deals n).map fun d => ((n + median n d + aceW n d : Int).negOnePow : Int)).sum|
      ≤ Q n := by
  set f : List Bool → Int := fun d => ((n + median n d + aceW n d : Int).negOnePow : Int) with hf
  have h1 : ((List.range (2 * n)).map fun r => ((deals n).map fun d => f (rot (r + 1) d)).sum) =
      (List.range (2 * n)).map fun _ => ((deals n).map f).sum :=
    List.map_congr_left fun r _ => sum_rot n (r + 1) f
  have h2 : (2 * n : Int) * ((deals n).map f).sum =
      ((deals n).map fun d => ((List.range (2 * n)).map fun r => f (rot (r + 1) d)).sum).sum := by
    rw [← Generic.sum_swap (List.range (2 * n)) (deals n) (fun r d => f (rot (r + 1) d)), h1]
    simp
  rw [← abs_of_nonneg (by positivity : (0 : Int) ≤ 2 * n), ← abs_mul, h2]
  have h3 : ((deals n).map fun d => ((List.range (2 * n)).map fun r => f (rot (r + 1) d)).sum) =
      (deals n).map fun d => ((intRange (-n) n).map fun c =>
        ((n + G n d c - c : Int).negOnePow : Int) * vis d c).sum :=
    List.map_congr_left fun d hd => rot_sign_sum (mem_deals.2 (mem_deals.1 hd))
  rw [h3]
  have h4 : (Q n : Int) = ((deals n).map fun d => ((intRange (-n) n).map fun c =>
        |((n + G n d c - c : Int).negOnePow : Int) * vis d c|).sum).sum := by
    simp only [Q, Nat.cast_list_sum, List.map_map, abs_mul, Int.abs_negOnePow, one_mul]
    congr 1
    apply List.map_congr_left
    intro d _
    simp only [Function.comp, visAbs, Nat.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c _
    simp
  rw [h4]
  calc _ ≤ ((deals n).map fun d => |((intRange (-n) n).map fun c =>
        ((n + G n d c - c : Int).negOnePow : Int) * vis d c).sum|).sum := by
        have := Generic.abs_sum_le ((deals n).map fun d => ((intRange (-n) n).map fun c =>
          ((n + G n d c - c : Int).negOnePow : Int) * vis d c).sum)
        simpa [List.map_map, Function.comp_def] using this
    _ ≤ _ := by
        apply List.sum_le_sum
        intro d _
        simpa [List.map_map, Function.comp_def] using Generic.abs_sum_le
          ((intRange (-n) n).map fun c => ((n + G n d c - c : Int).negOnePow : Int) * vis d c)

end Whist.Limit
