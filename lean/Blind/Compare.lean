import Blind.Game
import Whist.Basic
import Whist.Deals

/-!
# The blind definition agrees with `Whist.V`

For any hands `l`, `r` with no card repeated anywhere (`(l ++ r).Nodup`: each hand
duplicate-free and the hands disjoint), and any number of tricks `k`:

* `val k true  l r =  V k l r`   (L leads), and
* `val k false l r = -V k r l`   (R leads; `V` is from the leader's point of view).

Hence `S l r = Whist.value l r`. Equal hand sizes are not needed.
-/

namespace Blind

open Whist (V maxOver minOver)

theorem foldl_max_assoc (ys : List Int) (x y : Int) :
    ys.foldl max (max x y) = max x (ys.foldl max y) := by
  induction ys generalizing x y with
  | nil => rfl
  | cons z zs ih => simp only [List.foldl, Int.max_assoc, ih]

theorem foldl_min_assoc (ys : List Int) (x y : Int) :
    ys.foldl min (min x y) = min x (ys.foldl min y) := by
  induction ys generalizing x y with
  | nil => rfl
  | cons z zs ih => simp only [List.foldl, Int.min_assoc, ih]

theorem best_true_map (g : Nat → Int) (l : List Nat) : best true (l.map g) = maxOver g l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [best, List.map_cons, List.foldl_cons, ↓reduceIte] at ih ⊢
      rw [foldl_max_assoc, ih]; rfl

theorem best_false_map (g : Nat → Int) (l : List Nat) : best false (l.map g) = minOver g l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [best, List.map_cons, List.foldl_cons, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      rw [foldl_min_assoc, ih]; rfl

theorem maxOver_congr' {f g : Nat → Int} {l : List Nat} (h : ∀ a ∈ l, f a = g a) :
    maxOver f l = maxOver g l := by
  rw [← best_true_map, ← best_true_map, List.map_congr_left h]

theorem minOver_congr' {f g : Nat → Int} {l : List Nat} (h : ∀ a ∈ l, f a = g a) :
    minOver f l = minOver g l := by
  rw [← best_false_map, ← best_false_map, List.map_congr_left h]

theorem neg_maxOver (f : Nat → Int) (l : List Nat) :
    -maxOver f l = minOver (fun a => -f a) l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t => simp only [maxOver, minOver] at ih ⊢; rw [← ih]; omega

/-- With distinct cards, removing the card at each position is `erase`. -/
theorem picks_eq (l : List Nat) (h : l.Nodup) : picks l = l.map fun a => (a, l.erase a) := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [List.nodup_cons] at h
    simp only [picks, List.map_cons, List.erase_cons_head, ih h.2, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    have : c ≠ a := fun e => h.1 (e ▸ ha)
    simp [this]

theorem nodup_erase_append {l r : List Nat} (h : (l ++ r).Nodup) (a b : Nat) :
    (l.erase a ++ r.erase b).Nodup :=
  h.sublist (List.erase_sublist.append List.erase_sublist)

theorem val_eq (k : Nat) : ∀ (l r : List Nat), (l ++ r).Nodup →
    val k true l r = V k l r ∧ val k false l r = -V k r l := by
  induction k with
  | zero => intro l r _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro l r h
    have h' := List.nodup_append.mp h
    have ih' := fun a b => ih (l.erase a) (r.erase b) (nodup_erase_append h a b)
    constructor
    · simp only [val, V, picks_eq l h'.1, picks_eq r h'.2.1, List.map_map, Function.comp_def,
        best_true_map, best_false_map]
      apply maxOver_congr'; intro a _
      apply minOver_congr'; intro b _
      rw [(ih' a b).1, (ih' a b).2]; omega
    · simp only [val, V, picks_eq l h'.1, picks_eq r h'.2.1, List.map_map, Function.comp_def,
        best_true_map, best_false_map, neg_maxOver]
      apply minOver_congr'; intro b hb
      rw [← Int.neg_neg (maxOver _ l), neg_maxOver]
      congr 1
      apply minOver_congr'; intro a ha
      have hab : a ≠ b := h'.2.2 a ha b hb
      rw [(ih' a b).1, (ih' a b).2]
      by_cases h1 : a > b
      · have h2 : ¬ b > a := by omega
        simp only [h1, h2, ↓reduceIte]; omega
      · have h2 : b > a := by omega
        simp only [h1, h2, ↓reduceIte]; omega

/-- **Agreement.** For any two hands with no repeated card (within or across hands),
the blind optimal score `S l r` (L to lead) equals `Whist.value l r`. -/
theorem S_eq_value (l r : List Nat) (h : (l ++ r).Nodup) : S l r = Whist.value l r :=
  (val_eq l.length l r h).1

-- Deal sums also agree (different enumerations of the deals), checked for n ≤ 4.
example : ∀ n, n ≤ 4 → sumS n = Whist.dealSum n := by decide +kernel

#print axioms S_eq_value

end Blind
