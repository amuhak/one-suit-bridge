import Whist.Limit.Defs
import Mathlib.Data.Nat.Choose.Central

/-!
# Tail of the maximum, and binomial bounds (`proof/limit.md` §5 Lemma 4′, `proof/L6.md` A1)

Reflection after the first visit to `h` maps `{M ≥ h}` injectively to the sequences with
`n + h` up-steps, so `#{M ≥ h} ≤ C(2n, n+h)`, and `C(2n, n+h)(n + h²) ≤ n C(2n, n)`
(induction on `h`). Hand swap (`map not`) gives the same for `−m`.
-/

namespace Whist.Limit
open Whist

namespace Tail

/-! ## Counting lists by number of `true`s -/

theorem count_boolLists : ∀ (k j : Nat),
    ((boolLists k).filter fun d => d.count true == j).length = k.choose j
  | 0, j => by cases j <;> simp [boolLists]
  | k + 1, 0 => by
    have := count_boolLists k 0
    simp only [boolLists, List.filter_append, List.length_append, List.filter_map,
      List.length_map] at this ⊢
    have e1 : ((boolLists k).filter ((fun d => d.count true == 0) ∘ (true :: ·))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro a _; simp [List.count_cons]
    have e2 : ((boolLists k).filter ((fun d => d.count true == 0) ∘ (false :: ·))).length =
        ((boolLists k).filter fun d => d.count true == 0).length := by
      congr 1
    rw [e1, e2, this]; simp
  | k + 1, j + 1 => by
    have h1 := count_boolLists k j
    have h2 := count_boolLists k (j + 1)
    simp only [boolLists, List.filter_append, List.length_append, List.filter_map,
      List.length_map] at h1 h2 ⊢
    have e1 : ((boolLists k).filter ((fun d => d.count true == j + 1) ∘ (true :: ·))).length =
        ((boolLists k).filter fun d => d.count true == j).length := by
      congr 1; apply List.filter_congr; intro a _; simp [List.count_cons]
    have e2 : ((boolLists k).filter ((fun d => d.count true == j + 1) ∘ (false :: ·))).length =
        ((boolLists k).filter fun d => d.count true == j + 1).length := by
      congr 1
    rw [e1, e2, h1, h2, Nat.choose_succ_succ]

theorem len_filter_le {l l' : List (List Bool)} (hl : l.Nodup) (hl' : l'.Nodup)
    {p q : List Bool → Bool} (f : List Bool → List Bool)
    (hf : ∀ a ∈ l, p a = true → f a ∈ l' ∧ q (f a) = true)
    (hinj : ∀ a ∈ l, p a = true → ∀ b ∈ l, p b = true → f a = f b → a = b) :
    (l.filter p).length ≤ (l'.filter q).length := by
  rw [← List.toFinset_card_of_nodup (hl.filter _), ← List.toFinset_card_of_nodup (hl'.filter _)]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro a ha
    simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter] at ha ⊢
    obtain ⟨h1, h2⟩ := hf a ha.1 ha.2
    exact ⟨h1, h2⟩
  · intro a ha b hb hab
    simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter] at ha hb
    exact hinj a ha.1 ha.2 b hb.1 hb.2 hab

/-! ## Reflection -/

/-- Reflect: from the first time the level `≥ h` is reached, flip all remaining steps. -/
def refl (h : Int) : Int → List Bool → List Bool
  | _, [] => []
  | s, x :: xs => if h ≤ s then (x :: xs).map not else x :: refl h (s + stepOf x) xs

theorem stepOf_not (x : Bool) : stepOf (!x) = -stepOf x := by cases x <;> simp [stepOf]

theorem psum_cons (x : Bool) (xs : List Bool) : psum (x :: xs) = stepOf x + psum xs := by
  simp [psum]

theorem psum_map_not : ∀ l : List Bool, psum (l.map not) = -psum l
  | [] => by simp [psum]
  | x :: xs => by
    simp only [List.map_cons, psum_cons, psum_map_not xs, stepOf_not]; ring

theorem psum_eq : ∀ l : List Bool, psum l = (l.length : Int) - 2 * (l.count true : Int)
  | [] => by simp [psum]
  | x :: xs => by
    rw [psum_cons, psum_eq xs]
    cases x <;> simp [stepOf] <;> ring

theorem length_refl (h : Int) : ∀ (s : Int) (l : List Bool), (refl h s l).length = l.length
  | _, [] => by simp [refl]
  | s, x :: xs => by
    unfold refl; split_ifs
    · simp
    · simp [length_refl h]

theorem mem_levelsFrom_self (s : Int) (l : List Bool) : s ∈ levelsFrom s l := by
  cases l <;> simp [levelsFrom]

theorem refl_aux (h : Int) : ∀ (l : List Bool) (s : Int), s ≤ h →
    (∃ y ∈ levelsFrom s l, h ≤ y) →
    (∃ y ∈ levelsFrom s (refl h s l), h ≤ y) ∧ refl h s (refl h s l) = l ∧
      psum (refl h s l) = 2 * (h - s) - psum l
  | [], s, hs, ⟨y, hy, hhy⟩ => by
    simp only [levelsFrom, List.mem_singleton] at hy
    subst hy
    refine ⟨⟨y, by simp [refl, levelsFrom], hhy⟩, by simp [refl], ?_⟩
    simp [refl, psum]; omega
  | x :: xs, s, hs, ⟨y, hy, hhy⟩ => by
    by_cases hc : h ≤ s
    · have hsh : s = h := le_antisymm hs hc
      have e : refl h s (x :: xs) = (x :: xs).map not := by simp [refl, hc]
      refine ⟨⟨s, mem_levelsFrom_self _ _, hc⟩, ?_, ?_⟩
      · rw [e]
        have e2 : refl h s ((x :: xs).map not) = ((x :: xs).map not).map not := by
          simp only [List.map_cons, refl, hc, ite_true]
        rw [e2]; simp [List.map_map, Function.comp_def]
      · rw [e, psum_map_not]; omega
    · have hc' : s < h := by omega
      have e : refl h s (x :: xs) = x :: refl h (s + stepOf x) xs := by simp [refl, hc]
      have hy' : ∃ y ∈ levelsFrom (s + stepOf x) xs, h ≤ y := by
        simp only [levelsFrom, List.mem_cons] at hy
        rcases hy with rfl | hy
        · omega
        · exact ⟨y, hy, hhy⟩
      have hs' : s + stepOf x ≤ h := by cases x <;> simp [stepOf] <;> omega
      obtain ⟨i1, i2, i3⟩ := refl_aux h xs (s + stepOf x) hs' hy'
      rw [e]
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨z, hz, hhz⟩ := i1
        exact ⟨z, by simp only [levelsFrom, List.mem_cons]; exact Or.inr hz, hhz⟩
      · have e2 : refl h s (x :: refl h (s + stepOf x) xs) =
            x :: refl h (s + stepOf x) (refl h (s + stepOf x) xs) := by simp [refl, hc]
        rw [e2, i2]
      · rw [psum_cons, i3, psum_cons]; ring

end Tail
open Tail

theorem length_deals (n : Nat) : (deals n).length = (2 * n).choose n := by
  rw [← count_boolLists (2 * n) n]; rfl

theorem dealCount_max_le (n h : Nat) (hn : h ≤ n) :
    dealCount n (fun d => decide ((h : Int) ≤ pathMax d)) ≤ (2 * n).choose (n - h) := by
  rw [← count_boolLists (2 * n) (n - h)]
  unfold dealCount
  refine len_filter_le (nodup_deals n) (nodup_boolLists _) (refl h 0) ?_ ?_
  · intro d hd hp
    simp only [decide_eq_true_eq] at hp
    obtain ⟨hl, hc⟩ := mem_deals.1 hd
    have hit : ∃ y ∈ levelsFrom 0 d, (h : Int) ≤ y := ⟨_, pathMax_mem d, hp⟩
    obtain ⟨-, -, i3⟩ := refl_aux h d 0 (by omega) hit
    have p0 := psum_eq d
    have p1 := psum_eq (refl h 0 d)
    rw [length_refl, hl] at p1
    rw [hl, hc] at p0
    refine ⟨mem_boolLists.2 (by rw [length_refl, hl]), ?_⟩
    simp only [beq_iff_eq]
    omega
  · intro a ha pa b hb pb hab
    simp only [decide_eq_true_eq] at pa pb
    have ia := (refl_aux h a 0 (by omega) ⟨_, pathMax_mem a, pa⟩).2.1
    have ib := (refl_aux h b 0 (by omega) ⟨_, pathMax_mem b, pb⟩).2.1
    rw [← ia, ← ib, hab]

theorem choose_mul_le (n : Nat) : ∀ h, h ≤ n →
    (2 * n).choose (n - h) * (n + h ^ 2) ≤ n * (2 * n).choose n
  | 0, _ => by simp [Nat.mul_comm]
  | h + 1, hh => by
    have ih := choose_mul_le n h (by omega)
    obtain ⟨e, rfl⟩ : ∃ e, n = h + 1 + e := ⟨n - (h + 1), by omega⟩
    have hk := Nat.choose_succ_right_eq (2 * (h + 1 + e)) e
    have e1 : h + 1 + e - h = e + 1 := by omega
    have e2 : h + 1 + e - (h + 1) = e := by omega
    have e3 : 2 * (h + 1 + e) - e = (h + 1 + e) + h + 1 := by omega
    rw [e1] at ih
    rw [e2]
    rw [e3] at hk
    -- hk : b * (e+1) = a * (n+h+1), with a = C(2n, e), b = C(2n, e+1)
    generalize (2 * (h + 1 + e)).choose e = a at *
    generalize (2 * (h + 1 + e)).choose (e + 1) = b at *
    generalize (2 * (h + 1 + e)).choose (h + 1 + e) = C at *
    apply Nat.le_of_mul_le_mul_left (c := h + 1 + e + h + 1) _ (by omega)
    have poly : (e + 1) * (h + 1 + e + (h + 1) ^ 2) ≤ (h + 1 + e + h + 1) * (h + 1 + e + h ^ 2) := by
      nlinarith [Nat.zero_le (h * (h + 1) * (2 * h + 1))]
    calc (h + 1 + e + h + 1) * (a * (h + 1 + e + (h + 1) ^ 2))
        = (a * (h + 1 + e + h + 1)) * (h + 1 + e + (h + 1) ^ 2) := by ring
      _ = (b * (e + 1)) * (h + 1 + e + (h + 1) ^ 2) := by rw [hk]
      _ = b * ((e + 1) * (h + 1 + e + (h + 1) ^ 2)) := by ring
      _ ≤ b * ((h + 1 + e + h + 1) * (h + 1 + e + h ^ 2)) := Nat.mul_le_mul_left _ poly
      _ = (h + 1 + e + h + 1) * (b * (h + 1 + e + h ^ 2)) := by ring
      _ ≤ (h + 1 + e + h + 1) * ((h + 1 + e) * C) := Nat.mul_le_mul_left _ ih

theorem count_max_ge (n h : Nat) :
    dealCount n (fun d => decide ((h : Int) ≤ pathMax d)) * (n + h ^ 2) ≤ n * (deals n).length := by
  rw [length_deals]
  by_cases hh : h ≤ n
  · exact le_trans (Nat.mul_le_mul_right _ (dealCount_max_le n h hh)) (choose_mul_le n h hh)
  · have : dealCount n (fun d => decide ((h : Int) ≤ pathMax d)) = 0 := by
      unfold dealCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro d hd
      have := pathMax_le (mem_deals.1 hd |> fun _ => hd)
      simp; omega
    rw [this]; simp

theorem countP_or_le {α : Type _} (p q : α → Bool) : ∀ l : List α,
    l.countP (fun a => p a || q a) ≤ l.countP p + l.countP q
  | [] => by simp
  | x :: xs => by
    have := countP_or_le p q xs
    simp only [List.countP_cons]
    cases hp : p x <;> cases hq : q x <;> simp <;> omega

theorem pathMax_map_not (d : List Bool) : pathMax (d.map not) = -pathMin d := by
  have key : ∀ (s : Int) (l : List Bool),
      levelsFrom s (l.map not) = (levelsFrom (-s) l).map (fun x => -x) := by
    intro s l
    induction l generalizing s with
    | nil => simp [levelsFrom]
    | cons x xs ih =>
      simp only [List.map_cons, levelsFrom, ih, stepOf_not]
      congr 2 <;> ring
  have key2 : ∀ l : List Int, (l.map (fun x => -x)).foldr max 0 = -(l.foldr min 0) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih, max_neg_neg]
  unfold pathMax pathMin bridge
  rw [key, neg_zero, key2]

theorem count_min_le (n h : Nat) :
    dealCount n (fun d => decide (pathMin d ≤ -(h : Int))) * (n + h ^ 2) ≤ n * (deals n).length := by
  refine le_trans (Nat.mul_le_mul_right _ ?_) (count_max_ge n h)
  unfold dealCount
  have mm : ∀ d : List Bool, (d.map not).map not = d := fun d => by simp [List.map_map, Function.comp_def]
  refine len_filter_le (nodup_deals n) (nodup_deals n) (fun d => d.map not) ?_ ?_
  · intro d hd hp
    simp only [decide_eq_true_eq] at hp ⊢
    refine ⟨Whist.map_not_mem_deals hd, ?_⟩
    rw [pathMax_map_not]; omega
  · intro a _ _ b _ _ hab
    rw [← mm a, ← mm b, hab]

/-- `P(H* > ρ) ≤ 2n / (n + (ρ+1)²)`. -/
theorem count_hstar (n ρ : Nat) :
    dealCount n (fun d => decide ((ρ : Int) < hstar d)) * (n + (ρ + 1) ^ 2) ≤
      2 * n * (deals n).length := by
  have h1 := count_max_ge n (ρ + 1)
  have h2 := count_min_le n (ρ + 1)
  have hle : dealCount n (fun d => decide ((ρ : Int) < hstar d)) ≤
      dealCount n (fun d => decide (((ρ + 1 : Nat) : Int) ≤ pathMax d)) +
      dealCount n (fun d => decide (pathMin d ≤ -((ρ + 1 : Nat) : Int))) := by
    unfold dealCount
    simp only [← List.countP_eq_length_filter]
    refine le_trans (List.countP_mono_left (q := fun d => decide (((ρ + 1 : Nat) : Int) ≤ pathMax d) ||
      decide (pathMin d ≤ -((ρ + 1 : Nat) : Int))) ?_) (countP_or_le _ _ _)
    intro d _ hd
    simp only [decide_eq_true_eq, Bool.or_eq_true] at hd ⊢
    unfold hstar at hd
    push_cast
    rcases le_total (pathMax d) (-pathMin d) with h | h
    · rw [max_eq_right h] at hd; right; omega
    · rw [max_eq_left h] at hd; left; omega
  calc _ ≤ (_ + _) * (n + (ρ + 1) ^ 2) := Nat.mul_le_mul_right _ hle
    _ = _ + _ := add_mul _ _ _
    _ ≤ _ := Nat.add_le_add h1 h2
    _ = _ := by ring

theorem central_sq : ∀ m : Nat, (Nat.centralBinom m) ^ 2 * (2 * m + 1) ≤ 16 ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := central_sq m
    have hk := Nat.succ_mul_centralBinom_succ m
    generalize Nat.centralBinom (m + 1) = c' at *
    generalize Nat.centralBinom m = c at *
    apply Nat.le_of_mul_le_mul_left (c := (m + 1) ^ 2) _ (by positivity)
    have e1 : (m + 1) ^ 2 * (c' ^ 2 * (2 * (m + 1) + 1)) =
        4 * (2 * m + 1) * (2 * m + 3) * (c ^ 2 * (2 * m + 1)) := by
      have : ((m + 1) * c') ^ 2 = (2 * (2 * m + 1) * c) ^ 2 := by rw [hk]
      nlinarith [this]
    rw [e1]
    calc 4 * (2 * m + 1) * (2 * m + 3) * (c ^ 2 * (2 * m + 1))
        ≤ 4 * (2 * m + 1) * (2 * m + 3) * 16 ^ m := Nat.mul_le_mul_left _ ih
      _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := by
          apply Nat.mul_le_mul_right; nlinarith
      _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring

/-- `C(N, j)² (N + 1) ≤ 4^N`. -/
theorem choose_sq_le (N j : Nat) : (N.choose j) ^ 2 * (N + 1) ≤ 4 ^ N := by
  have h1 : N.choose j ≤ N.choose (N / 2) := Nat.choose_le_middle j N
  have h2 : (N.choose (N / 2)) ^ 2 * (N + 1) ≤ 4 ^ N := by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' N
    · have := central_sq m
      rw [Nat.centralBinom_eq_two_mul_choose] at this
      have e : 2 * m / 2 = m := by omega
      rw [e, pow_mul]; norm_num; exact this
    · have c := central_sq (m + 1)
      rw [Nat.centralBinom_eq_two_mul_choose] at c
      have hs := Nat.choose_succ_succ (2 * m + 1) m
      have hsym := Nat.choose_symm_half m
      have e : (2 * m + 1) / 2 = m := by omega
      have e2 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
      rw [e2] at c
      rw [← Nat.succ_eq_add_one, Nat.choose_succ_succ, hsym] at c
      rw [e]
      generalize (2 * m + 1).choose m = b at *
      have e3 : (4 : Nat) ^ (2 * m + 1) = 4 * 16 ^ m := by rw [pow_succ, pow_mul]; ring
      rw [e3]
      simp only [Nat.succ_eq_add_one, pow_succ] at c
      nlinarith [c, Nat.zero_le (b ^ 2)]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 2)) h2

/-- `4^n ≤ 2n C(2n, n)` for `n ≥ 1`. -/
theorem four_pow_le (n : Nat) (hn : 1 ≤ n) : 4 ^ n ≤ 2 * n * (2 * n).choose n := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  exact Nat.four_pow_le_two_mul_self_mul_centralBinom n hn

end Whist.Limit
