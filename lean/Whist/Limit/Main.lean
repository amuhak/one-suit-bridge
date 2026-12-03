import Whist.Limit.Generic
import Whist.Limit.NearZero
import Whist.Limit.LemmaA
import Whist.Limit.Split
import Whist.Limit.Cycle
import Whist.Limit.Tail

/-!
# The average score tends to `−1/2` (`proof/limit.md` §8)

`S̄ₙ = dealSum n / C(2n, n)` is the average, over all deals, of the leader's score under
optimal play (`Whist/Deals.lean`).
-/

namespace Whist.Limit
open Whist Filter Topology

namespace Main
variable {n : Nat} {d : List Bool}

/-! ## Generic list counting -/

theorem length_filter_mono {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) : (l.filter p).length ≤ (l.filter q).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left h

theorem length_filter_add_le {α : Type} (l : List α) {p q r : α → Bool}
    (hp : ∀ x ∈ l, p x = true → r x = true) (hq : ∀ x ∈ l, q x = true → r x = true)
    (hpq : ∀ x ∈ l, p x = true → q x = true → False) :
    (l.filter p).length + (l.filter q).length ≤ (l.filter r).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
      (fun y hy => hq y (List.mem_cons_of_mem _ hy))
      (fun y hy => hpq y (List.mem_cons_of_mem _ hy))
    have hx1 := hp x (List.mem_cons_self ..)
    have hx2 := hq x (List.mem_cons_self ..)
    have hx3 := hpq x (List.mem_cons_self ..)
    simp only [List.filter_cons]
    by_cases a : p x = true <;> by_cases b : q x = true <;> by_cases c : r x = true <;>
      simp_all <;> omega

/-- Fibre decomposition of a count. -/
theorem length_filter_le_sum {α : Type} (l : List α) (p : α → Bool) (f : α → Nat)
    (s : Finset Nat) (h : ∀ x ∈ l, p x = true → f x ∈ s) :
    (l.filter p).length ≤ ∑ u ∈ s, (l.filter fun x => p x && f x == u).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    have key : ∀ u, ((x :: l).filter fun x => p x && f x == u).length =
        (if p x = true ∧ f x = u then 1 else 0) + (l.filter fun x => p x && f x == u).length := by
      intro u
      rw [List.filter_cons]
      by_cases a : p x = true <;> by_cases b : f x = u <;> simp [a, b] <;> omega
    simp only [key, Finset.sum_add_distrib]
    by_cases a : p x = true
    · have hs := hx a
      have : ∑ u ∈ s, (if p x = true ∧ f x = u then 1 else 0) = 1 := by
        simp [a, hs]
      rw [this, List.filter_cons]; simp only [a, ↓reduceIte]
      simp only [List.length_cons]
      omega
    · have : ∑ u ∈ s, (if p x = true ∧ f x = u then 1 else 0) = 0 := by simp [a]
      rw [this, List.filter_cons]; simp only [a]
      simpa using ih

/-! ## Step 1: the estimate on `|2 dealSum + C|` -/

theorem abs_bound (n : Nat) :
    |2 * dealSum n + ((deals n).length : Int)| ≤
      |((deals n).map fun d => ((n + median n d + aceW n d : Int).negOnePow : Int)).sum| +
        2 * (dealCount n (nearZero n) : Int) := by
  have h1 := star_identity n
  have h2 := dealSum_eq_neg_count_oddH' n
  set g := ((deals n).map fun d => ((n + median n d + aceW n d : Int).negOnePow : Int)).sum
  have hz : dealCount n (fun d => zeroCase n d && aceW n d == 1) ≤ dealCount n (zeroCase n) :=
    length_filter_mono _ fun d _ h => by simpa using (Bool.and_eq_true_iff.1 h).1
  have he1 : dealCount n (fun d => exc n d && gc n d) ≤ dealCount n (exc n) :=
    length_filter_mono _ fun d _ h => (Bool.and_eq_true_iff.1 h).1
  have he2 : dealCount n (fun d => exc n d && !gc n d) ≤ dealCount n (exc n) :=
    length_filter_mono _ fun d _ h => (Bool.and_eq_true_iff.1 h).1
  have hnz : dealCount n (zeroCase n) + dealCount n (exc n) ≤ dealCount n (nearZero n) :=
    length_filter_add_le _ (fun d hd h => zero_nz (by simpa using hd) h)
      (fun d hd h => exc_nz (by simpa using hd) h)
      (fun d _ h1 h2 => by simp [exc, h1] at h2)
  have := neg_abs_le g
  have := le_abs_self g
  rw [abs_le]
  constructor <;> linarith

theorem step_I (n K : Nat) :
    (2 * n * (2 * K + 1) : ℝ) * |2 * (dealSum n : ℝ) + (deals n).length| ≤
      2 * (2 * n * (2 * K + 1)) * (dealCount n (fun d => decide (D d (median n d) ≤ K)) : ℝ) +
        20 * n * (deals n).length + 21 * (2 * K + 1) * (Q n : ℝ) := by
  have h1 := abs_bound n
  have h2 := gen_bound n
  have h3 : (2 * n * (2 * K + 1 : Nat) * dealCount n (nearZero n) : Int) ≤
      2 * n * (2 * K + 1) * dealCount n (fun d => decide (D d (median n d) ≤ K)) +
        10 * n * (deals n).length + 10 * (2 * K + 1) * Q n := by
    exact_mod_cast nz_bound n K
  set g := |((deals n).map fun d => ((n + median n d + aceW n d : Int).negOnePow : Int)).sum|
  set X := |2 * dealSum n + ((deals n).length : Int)|
  have hm : (0 : Int) ≤ 2 * n * (2 * K + 1) := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 hm
  have h5 := mul_le_mul_of_nonneg_left h2 (show (0 : Int) ≤ 2 * K + 1 by positivity)
  have : (2 * n * (2 * K + 1) : Int) * X ≤
      2 * (2 * n * (2 * K + 1)) * (dealCount n (fun d => decide (D d (median n d) ≤ K)) : Int) +
        20 * n * (deals n).length + 21 * (2 * K + 1) * (Q n : Int) := by
    push_cast at h3
    nlinarith
  exact_mod_cast this

/-! ## Step 3: reduction to `D_𝐇 = k` -/

theorem length_filter_or_le {α : Type} (l : List α) {p q r : α → Bool}
    (h : ∀ x ∈ l, r x = true → p x = true ∨ q x = true) :
    (l.filter r).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    simp only [List.filter_cons]
    by_cases a : r x = true <;> by_cases b : p x = true <;> by_cases c : q x = true <;>
      simp_all <;> omega

theorem hstar_of (hd : d ∈ deals n) {ρ : Nat} (h : ¬ |median n d| ≤ (ρ : Int)) :
    (ρ : Int) < hstar d := by
  obtain ⟨s1, s2, -, -⟩ := median_spec (n := n) hd
  unfold hstar
  rw [abs_le, not_and_or, not_le, not_le] at h
  omega

theorem step_II (n K ρ : Nat) :
    dealCount n (fun d => decide (D d (median n d) ≤ K)) ≤
      1 + ∑ k ∈ Finset.range K,
        (dealCount n (fun d => D d (median n d) == k + 1 && decide (|median n d| ≤ ρ)) +
          dealCount n (fun d => decide ((ρ : Int) < hstar d))) := by
  have h := length_filter_le_sum (deals n) (fun d => decide (D d (median n d) ≤ K))
    (fun d => D d (median n d)) (Finset.range (K + 1)) (by
      intro d _ hp; simp at hp ⊢; omega)
  refine h.trans ?_
  rw [Finset.sum_range_succ']
  have h0 : ((deals n).filter fun d => decide (D d (median n d) ≤ K) && D d (median n d) == 0).length
      ≤ 1 := by
    refine le_trans (length_filter_mono _ fun d _ h => ?_) (Dmed_zero n)
    simpa using (Bool.and_eq_true_iff.1 h).2
  have hk : ∀ k ∈ Finset.range K,
      ((deals n).filter fun d => decide (D d (median n d) ≤ K) && D d (median n d) == k + 1).length
        ≤ dealCount n (fun d => D d (median n d) == k + 1 && decide (|median n d| ≤ ρ)) +
          dealCount n (fun d => decide ((ρ : Int) < hstar d)) := by
    intro k _
    refine le_trans (length_filter_or_le _ (p := fun d => D d (median n d) == k + 1 &&
      decide (|median n d| ≤ ρ)) (q := fun d => decide ((ρ : Int) < hstar d)) ?_) le_rfl
    intro d hd h
    have hd' : d ∈ deals n := hd
    by_cases hc : |median n d| ≤ (ρ : Int)
    · left; simp_all
    · right; simpa using hstar_of hd' hc
  have := Finset.sum_le_sum hk
  omega

/-! ## Steps 4, 5: Lemma A and the cycle bound -/

theorem single_bound {k j m : Nat} (hk : 1 ≤ k) (hN : m ≤ 2 * (2 * j + k)) :
    goodNum k j ^ 2 * m ^ 3 ≤ 8 * k ^ 2 * 4 ^ (2 * j + k) := by
  set N := 2 * j + k with hNdef
  have h1 := cycle_bound k j hk
  have h2 := choose_sq_le N j
  have h3 : (N * goodNum k j) ^ 2 ≤ (k * N.choose j) ^ 2 := Nat.pow_le_pow_left h1 2
  have h4 : m ^ 3 ≤ 8 * (N ^ 2 * (N + 1)) := by
    have : m ^ 3 ≤ (2 * N) ^ 3 := Nat.pow_le_pow_left hN 3
    calc m ^ 3 ≤ (2 * N) ^ 3 := this
      _ = 8 * N ^ 3 := by ring
      _ ≤ 8 * (N ^ 2 * (N + 1)) := by nlinarith [Nat.zero_le (N ^ 2)]
  calc goodNum k j ^ 2 * m ^ 3 ≤ goodNum k j ^ 2 * (8 * (N ^ 2 * (N + 1))) :=
        Nat.mul_le_mul_left _ h4
    _ = 8 * ((N * goodNum k j) ^ 2 * (N + 1)) := by ring
    _ ≤ 8 * ((k * N.choose j) ^ 2 * (N + 1)) := by gcongr
    _ = 8 * k ^ 2 * (N.choose j ^ 2 * (N + 1)) := by ring
    _ ≤ 8 * k ^ 2 * 4 ^ N := Nat.mul_le_mul_left _ h2

theorem prod_bound {n k U : Nat} (hk : 1 ≤ k) (h1 : n ≤ 2 * (2 * U + k))
    (h2 : n ≤ 2 * (2 * (n - k - U) + k)) (hUn : k + U ≤ n) :
    goodNum k U * goodNum k (n - k - U) * n ^ 3 ≤ 8 * k ^ 2 * 4 ^ n := by
  have a := single_bound (m := n) hk h1
  have b := single_bound (m := n) hk h2
  have hexp : 2 * U + k + (2 * (n - k - U) + k) = 2 * n := by omega
  have key : (goodNum k U * goodNum k (n - k - U) * n ^ 3) ^ 2 ≤ (8 * k ^ 2 * 4 ^ n) ^ 2 := by
    calc (goodNum k U * goodNum k (n - k - U) * n ^ 3) ^ 2
        = (goodNum k U ^ 2 * n ^ 3) * (goodNum k (n - k - U) ^ 2 * n ^ 3) := by ring
      _ ≤ (8 * k ^ 2 * 4 ^ (2 * U + k)) * (8 * k ^ 2 * 4 ^ (2 * (n - k - U) + k)) :=
        Nat.mul_le_mul a b
      _ = 64 * k ^ 4 * 4 ^ (2 * U + k + (2 * (n - k - U) + k)) := by ring
      _ = (8 * k ^ 2 * 4 ^ n) ^ 2 := by
        rw [hexp, pow_mul']; ring
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 key

theorem lemmaA_bound {n k ρ K : Nat} (hk : 1 ≤ k) (hkK : k ≤ K) (hn : 2 * ρ + 6 * K + 4 ≤ n) :
    n * dealCount n (fun d => D d (median n d) == k && decide (|median n d| ≤ ρ)) ≤
      32 * k ^ 2 * (ρ + 2 * k) * (deals n).length := by
  have hn1 : 1 ≤ n := by omega
  have hA := lemmaA n k ρ hk
  set W := (deals n).filter fun w => w.head? == some false && D w 0 == k &&
        decide (|2 * (N w 0 : Int) - n| ≤ ρ + 2 * k - 2) with hW
  set a := (n + 3 - ρ - 4 * k) / 2 with ha
  have hsum := length_filter_le_sum (deals n) (fun w => w.head? == some false && D w 0 == k &&
        decide (|2 * (N w 0 : Int) - n| ≤ ρ + 2 * k - 2)) (fun w => N w 0 - k)
      (Finset.Ico a (a + ρ + 2 * k)) (by
        intro w hw hp
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
        obtain ⟨⟨-, hD⟩, hab⟩ := hp
        have hN := N_eq_D_add_N w 0
        rw [abs_le] at hab
        simp only [Finset.mem_Ico]
        omega)
  have hterm : ∀ u ∈ Finset.Ico a (a + ρ + 2 * k),
      n ^ 3 * ((deals n).filter fun w => (w.head? == some false && D w 0 == k &&
        decide (|2 * (N w 0 : Int) - n| ≤ ρ + 2 * k - 2)) && (N w 0 - k == u)).length ≤
        8 * k ^ 2 * 4 ^ n := by
    intro u hu
    simp only [Finset.mem_Ico] at hu
    have h1 : ((deals n).filter fun w => (w.head? == some false && D w 0 == k &&
        decide (|2 * (N w 0 : Int) - n| ≤ ρ + 2 * k - 2)) && (N w 0 - k == u)).length ≤
        ((deals n).filter fun w => w.head? == some false && D w 0 == k && N w 0 == k + u).length :=
      length_filter_mono _ fun w _ hp => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hp ⊢
        obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := hp
        have := N_eq_D_add_N w 0
        exact ⟨⟨h1, h2⟩, by omega⟩
    have h2 := split_bound n k u hk
    have h3 := prod_bound (n := n) (k := k) (U := u) hk (by omega) (by omega) (by omega)
    calc _ ≤ n ^ 3 * (goodNum k u * goodNum k (n - k - u)) :=
          Nat.mul_le_mul_left _ (h1.trans h2)
      _ ≤ _ := by rw [mul_comm]; exact h3
  have hS : n ^ 3 * ∑ u ∈ Finset.Ico a (a + ρ + 2 * k),
      ((deals n).filter fun w => (w.head? == some false && D w 0 == k &&
        decide (|2 * (N w 0 : Int) - n| ≤ ρ + 2 * k - 2)) && (N w 0 - k == u)).length ≤
      (ρ + 2 * k) * (8 * k ^ 2 * 4 ^ n) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    simp only [Nat.card_Ico, smul_eq_mul]
    rw [show a + ρ + 2 * k - a = ρ + 2 * k by omega]
  have hWlen : n ^ 3 * W.length ≤ (ρ + 2 * k) * (8 * k ^ 2 * 4 ^ n) :=
    (Nat.mul_le_mul_left _ hsum).trans hS
  have h4 := four_pow_le n hn1
  rw [← length_deals] at h4
  have h5 : n ^ 2 * (n * dealCount n (fun d => D d (median n d) == k &&
      decide (|median n d| ≤ ρ))) ≤ n ^ 2 * (32 * k ^ 2 * (ρ + 2 * k) * (deals n).length) := by
    calc n ^ 2 * (n * dealCount n (fun d => D d (median n d) == k &&
        decide (|median n d| ≤ ρ)))
        = n ^ 3 * dealCount n (fun d => D d (median n d) == k &&
        decide (|median n d| ≤ ρ)) := by ring
      _ ≤ n ^ 3 * (2 * n * W.length) := Nat.mul_le_mul_left _ hA
      _ = 2 * n * (n ^ 3 * W.length) := by ring
      _ ≤ 2 * n * ((ρ + 2 * k) * (8 * k ^ 2 * 4 ^ n)) := Nat.mul_le_mul_left _ hWlen
      _ ≤ 2 * n * ((ρ + 2 * k) * (8 * k ^ 2 * (2 * n * (deals n).length))) := by gcongr
      _ = n ^ 2 * (32 * k ^ 2 * (ρ + 2 * k) * (deals n).length) := by ring
  exact Nat.le_of_mul_le_mul_left h5 (by positivity)

/-! ## The explicit bound -/

theorem key (n K ρ : Nat) (hK : 1 ≤ K) (hn : 2 * ρ + 6 * K + 4 ≤ n) :
    |2 * (dealSum n : ℝ) + (deals n).length| ≤
      2 + (2 * K + 21) * ((deals n).length * (2 * n / (n + (ρ + 1) ^ 2))) +
        64 * K ^ 3 * (ρ + 2 * K) * (deals n).length / n + 10 * (deals n).length / (2 * K + 1) +
        21 * (deals n).length * Real.sqrt (2 * n * (2 * ρ + 1)) / (2 * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hT0 : ((dealCount n (fun d => decide ((ρ : Int) < hstar d)) : Nat) : ℝ) *
      (n + (ρ + 1) ^ 2) ≤ 2 * n * ((deals n).length : ℝ) := by
    exact_mod_cast count_hstar n ρ
  have hAk' : ∀ k ∈ Finset.range K,
      ((dealCount n (fun d => D d (median n d) == k + 1 && decide (|median n d| ≤ ρ)) : Nat) : ℝ) ≤
        32 * K ^ 2 * (ρ + 2 * K) * ((deals n).length : ℝ) / n := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h := lemmaA_bound (n := n) (k := k + 1) (ρ := ρ) (K := K) (by omega) (by omega) hn
    have h' : (n : ℝ) * ((dealCount n (fun d => D d (median n d) == k + 1 &&
        decide (|median n d| ≤ ρ)) : Nat) : ℝ) ≤
        32 * (k + 1 : ℝ) ^ 2 * (ρ + 2 * (k + 1 : ℝ)) * ((deals n).length : ℝ) := by
      exact_mod_cast h
    have hk1 : (k + 1 : ℝ) ≤ K := by exact_mod_cast hk
    rw [le_div_iff₀ hn0, mul_comm]
    refine h'.trans ?_
    have : (0 : ℝ) ≤ ((deals n).length : ℝ) := by positivity
    gcongr
  have hII : ((dealCount n (fun d => decide (D d (median n d) ≤ K)) : Nat) : ℝ) ≤ 1 +
      ∑ k ∈ Finset.range K,
        (((dealCount n (fun d => D d (median n d) == k + 1 && decide (|median n d| ≤ ρ)) : Nat) : ℝ) +
          ((dealCount n (fun d => decide ((ρ : Int) < hstar d)) : Nat) : ℝ)) := by
    exact_mod_cast step_II n K ρ
  have hQ := Q_le n ρ
  have hI := step_I n K
  set c : ℝ := ((deals n).length : ℝ) with hc
  set T : ℝ := ((dealCount n (fun d => decide ((ρ : Int) < hstar d)) : Nat) : ℝ) with hT
  set P : ℝ := ((dealCount n (fun d => decide (D d (median n d) ≤ K)) : Nat) : ℝ) with hP
  set sq := Real.sqrt (2 * n * (2 * ρ + 1)) with hsq
  have hK0 : (0 : ℝ) < 2 * K + 1 := by positivity
  have hρ : (0 : ℝ) < n + (ρ + 1) ^ 2 := by positivity
  have hTle : T ≤ c * (2 * n / (n + (ρ + 1) ^ 2)) := by
    rw [← mul_div_assoc, le_div_iff₀ hρ]; linarith
  have hPle : P ≤ 1 + K * T + K * (32 * K ^ 2 * (ρ + 2 * K) * c / n) := by
    refine hII.trans ?_
    have := Finset.sum_le_card_nsmul (Finset.range K)
      (fun k => (((dealCount n (fun d => D d (median n d) == k + 1 &&
        decide (|median n d| ≤ ρ)) : Nat) : ℝ) + T)) (32 * K ^ 2 * (ρ + 2 * K) * c / n + T)
      (fun k hk => by have := hAk' k hk; linarith)
    simp only [Finset.card_range, nsmul_eq_mul] at this
    linarith
  set X := |2 * (dealSum n : ℝ) + c|
  have hm : (0 : ℝ) < 2 * n * (2 * K + 1) := by positivity
  have hX : X ≤ 2 * P + 10 * c / (2 * K + 1) + 21 * (Q n : ℝ) / (2 * n) := by
    have e : (2 * n * (2 * K + 1) : ℝ) * (2 * P + 10 * c / (2 * K + 1) + 21 * (Q n : ℝ) / (2 * n))
        = 2 * (2 * n * (2 * K + 1)) * P + 20 * n * c + 21 * (2 * K + 1) * (Q n : ℝ) := by
      field_simp
      ring
    refine le_of_mul_le_mul_left ?_ hm
    rw [e]; exact hI
  have e2 : 21 * (Q n : ℝ) / (2 * n) ≤ 21 * (c * sq + 2 * n * T) / (2 * n) := by gcongr
  have e3 : 21 * (c * sq + 2 * n * T) / (2 * n) = 21 * c * sq / (2 * n) + 21 * T := by
    field_simp
  have e4 : 2 * (K * (32 * K ^ 2 * (ρ + 2 * K) * c / n)) =
      64 * K ^ 3 * (ρ + 2 * K) * c / n := by ring
  calc X ≤ 2 * (1 + K * T + K * (32 * K ^ 2 * (ρ + 2 * K) * c / n)) + 10 * c / (2 * K + 1) +
        (21 * c * sq / (2 * n) + 21 * T) := by linarith
    _ = 2 + (2 * K + 21) * T + 64 * K ^ 3 * (ρ + 2 * K) * c / n + 10 * c / (2 * K + 1) +
        21 * c * sq / (2 * n) := by rw [← e4]; ring
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hTle (show (0 : ℝ) ≤ 2 * K + 21 by positivity)
      linarith

/-! ## The limit -/

theorem rho_small (A : Nat) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ n : Nat in atTop, (Nat.sqrt (A ^ 2 * n) : ℝ) ≤ θ * n := by
  filter_upwards [eventually_ge_atTop ⌈(A : ℝ) ^ 2 / θ ^ 2⌉₊] with n hn
  have h1 : (A : ℝ) ^ 2 / θ ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h2 : (A : ℝ) ^ 2 ≤ θ ^ 2 * n := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at h1
  have h3 : ((Nat.sqrt (A ^ 2 * n) : Nat) : ℝ) ^ 2 ≤ A ^ 2 * n := by
    exact_mod_cast Nat.sqrt_le' (A ^ 2 * n)
  by_contra h
  push Not at h
  have hn0 : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_nonneg hθ.le hn0, mul_le_mul_of_nonneg_right h2 hn0]

theorem final_step (n K ρ : Nat) (hK : 1 ≤ K) (hn : 2 * ρ + 6 * K + 4 ≤ n) :
    |(dealSum n : ℝ) / ((2 * n).choose n) - (-1 / 2)| ≤
      1 / ((2 * n).choose n) + (2 * K + 21) * (n / (n + (ρ + 1) ^ 2)) +
        32 * K ^ 3 * (ρ + 2 * K) / n + 5 / (2 * K + 1) +
        21 * Real.sqrt (2 * n * (2 * ρ + 1)) / (4 * n) := by
  have h := key n K ρ hK hn
  rw [length_deals] at h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : (0 : ℝ) < ((2 * n).choose n : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  set c : ℝ := (((2 * n).choose n : ℕ) : ℝ)
  have hK0 : (0 : ℝ) < 2 * K + 1 := by positivity
  have hρ : (0 : ℝ) < n + (ρ + 1) ^ 2 := by positivity
  rw [show (dealSum n : ℝ) / c - (-1 / 2) = (2 * dealSum n + c) / (2 * c) by field_simp; ring,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * c), div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

theorem t1_bound {ε : ℝ} (hε : 0 < ε) {n : Nat} (hn : 5 / ε ≤ n) (hn1 : 1 ≤ n) :
    1 / (((2 * n).choose n : Nat) : ℝ) ≤ ε / 5 := by
  have hc : (2 * n : ℝ) ≤ ((2 * n).choose n : Nat) := by
    have := Nat.choose_le_middle 1 (2 * n)
    rw [Nat.choose_one_right, show 2 * n / 2 = n by omega] at this
    exact_mod_cast this
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  rw [div_le_iff₀ hε] at hn
  nlinarith

theorem t2_bound {ε : ℝ} (hε : 0 < ε) {K A n ρ : Nat} (hA : 1 ≤ A)
    (hAr : 5 * (2 * (K : ℝ) + 21) / ε < A) (hn0 : (0 : ℝ) < n)
    (h1 : (A : ℝ) ^ 2 * n < (ρ + 1) ^ 2) :
    (2 * K + 21) * ((n : ℝ) / (n + (ρ + 1) ^ 2)) < ε / 5 := by
  have hAp : (0 : ℝ) < A := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have h2 : (n : ℝ) / (n + (ρ + 1) ^ 2) ≤ 1 / (1 + A ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 : (1 : ℝ) / (1 + A ^ 2) ≤ 1 / A := by
    apply one_div_le_one_div_of_le hAp
    nlinarith
  have h4 : (2 * K + 21 : ℝ) * (1 / A) < ε / 5 := by
    rw [div_lt_iff₀ hε] at hAr
    rw [mul_one_div, div_lt_div_iff₀ hAp (by norm_num)]
    nlinarith
  calc _ ≤ (2 * K + 21 : ℝ) * (1 / A) := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ < _ := h4

theorem t3_bound {ε : ℝ} (_hε : 0 < ε) {K n ρ : Nat} (hn0 : (0 : ℝ) < n)
    (h1 : (ρ : ℝ) * (320 * K ^ 3) ≤ ε * n) (h2 : 640 * (K : ℝ) ^ 4 ≤ ε * n) :
    32 * (K : ℝ) ^ 3 * (ρ + 2 * K) / n ≤ ε / 5 := by
  rw [div_le_div_iff₀ hn0 (by norm_num)]
  nlinarith

theorem t4_bound {ε : ℝ} (hε : 0 < ε) {K : Nat} (hKr : 25 / ε < K) :
    5 / (2 * (K : ℝ) + 1) < ε / 5 := by
  have hKp : (0 : ℝ) < K := (div_pos (by norm_num) hε).trans hKr
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  rw [div_lt_iff₀ hε] at hKr
  nlinarith

theorem t5_bound {ε : ℝ} (hε : 0 < ε) {n ρ : Nat} (hn0 : (0 : ℝ) < n)
    (h1 : (ρ : ℝ) * 105 ^ 2 ≤ 2 * ε ^ 2 * n) (h2 : (105 : ℝ) ^ 2 ≤ 4 * ε ^ 2 * n) :
    21 * Real.sqrt (2 * n * (2 * ρ + 1)) / (4 * n) ≤ ε / 5 := by
  have hs : Real.sqrt (2 * n * (2 * ρ + 1)) ≤ 4 * n * ε / 105 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hρ0 : (0 : ℝ) ≤ ρ := by positivity
    have : (2 * n * (2 * ρ + 1) : ℝ) * 105 ^ 2 ≤ (4 * n * ε) ^ 2 := by nlinarith
    rw [div_pow]
    rw [le_div_iff₀ (by norm_num)]
    exact this
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem limit_aux (ε : ℝ) (hε : 0 < ε) : ∃ N : Nat, ∀ n ≥ N,
    |(dealSum n : ℝ) / ((2 * n).choose n) - (-1 / 2)| < ε := by
  obtain ⟨K0, hK0⟩ := exists_nat_gt (25 / ε)
  obtain ⟨K, hKdef⟩ : ∃ K, K = K0 + 1 := ⟨_, rfl⟩
  have hK : 1 ≤ K := by omega
  have hKr : (25 / ε : ℝ) < K := by
    have : (K0 : ℝ) < K := by rw [hKdef]; push_cast; linarith
    linarith
  obtain ⟨A0, hA0⟩ := exists_nat_gt (5 * (2 * K + 21) / ε)
  obtain ⟨A, hAdef⟩ : ∃ A, A = A0 + 1 := ⟨_, rfl⟩
  have hA : 1 ≤ A := by omega
  have hAr : (5 * (2 * K + 21) / ε : ℝ) < A := by
    have : (A0 : ℝ) < A := by rw [hAdef]; push_cast; linarith
    linarith
  have hKp : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = min (1 / 8) (min (ε / (320 * K ^ 3)) (2 * ε ^ 2 / 105 ^ 2)) :=
    ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθdef]
    refine lt_min (by norm_num) (lt_min ?_ ?_) <;> positivity
  have hθ1 : θ ≤ 1 / 8 := hθdef ▸ min_le_left _ _
  have hθ2 : θ ≤ ε / (320 * K ^ 3) := hθdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hθ3 : θ ≤ 2 * ε ^ 2 / 105 ^ 2 := hθdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℝ, N0 = 5 / ε + 640 * K ^ 4 / ε + 105 ^ 2 / (4 * ε ^ 2) + 12 * K + 8 :=
    ⟨_, rfl⟩
  have hev := (rho_small A hθ0).and (eventually_ge_atTop ⌈N0⌉₊)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hρ, hnN⟩ := hN n hn
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = Nat.sqrt (A ^ 2 * n) := ⟨_, rfl⟩
  rw [← hρdef] at hρ
  have hnr : N0 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnN)
  have q1 : 0 ≤ 5 / ε := by positivity
  have q2 : 0 ≤ 640 * (K : ℝ) ^ 4 / ε := by positivity
  have q3 : 0 ≤ 105 ^ 2 / (4 * ε ^ 2) := by positivity
  have p1 : 5 / ε ≤ n := by linarith
  have p2 : 640 * (K : ℝ) ^ 4 / ε ≤ n := by linarith
  have p3 : 105 ^ 2 / (4 * ε ^ 2) ≤ (n : ℝ) := by linarith
  have p4 : 12 * (K : ℝ) + 8 ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith [show (0:ℝ) < 12 * K + 8 by positivity]
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hρ8 : (ρ : ℝ) ≤ n / 8 := by nlinarith
  have hcond : 2 * ρ + 6 * K + 4 ≤ n := by
    have : (2 * ρ + 6 * K + 4 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hfs := final_step n K ρ hK hcond
  refine lt_of_le_of_lt hfs ?_
  have h1 : (A : ℝ) ^ 2 * n < (ρ + 1) ^ 2 := by
    rw [hρdef]; exact_mod_cast Nat.lt_succ_sqrt' (A ^ 2 * n)
  have hK3 : (0 : ℝ) < 320 * K ^ 3 := by positivity
  have r1 : (ρ : ℝ) * (320 * K ^ 3) ≤ ε * n := by
    have : θ * (320 * K ^ 3) ≤ ε := by rwa [le_div_iff₀ hK3] at hθ2
    nlinarith [mul_le_mul_of_nonneg_right hρ hK3.le]
  have r2 : 640 * (K : ℝ) ^ 4 ≤ ε * n := by
    rw [div_le_iff₀ hε] at p2; linarith
  have r3 : (ρ : ℝ) * 105 ^ 2 ≤ 2 * ε ^ 2 * n := by
    have : θ * 105 ^ 2 ≤ 2 * ε ^ 2 := by rwa [le_div_iff₀ (by norm_num)] at hθ3
    nlinarith [mul_le_mul_of_nonneg_right hρ (show (0 : ℝ) ≤ 105 ^ 2 by norm_num)]
  have r4 : (105 : ℝ) ^ 2 ≤ 4 * ε ^ 2 * n := by
    rw [div_le_iff₀ (by positivity)] at p3; linarith
  have := t1_bound hε p1 hn1
  have := t2_bound hε hA hAr hn0 h1
  have := t3_bound hε hn0 r1 r2
  have := t4_bound hε hKr
  have := t5_bound hε hn0 r3 r4
  linarith

end Main

/-- **Theorem.** `S̄ₙ → −1/2`. -/
theorem limit_half :
    Tendsto (fun n : Nat => (dealSum n : ℝ) / ((2 * n).choose n)) atTop (𝓝 (-1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Main.limit_aux ε hε
  exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact hN n hn⟩

end Whist.Limit
