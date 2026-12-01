import Whist.Deals
import Whist.LeadLemma

/-!
# The averaging identity, for all `n`

  `Σ_deals V(L,R) = −#{deals : V(L,R) + V(R,L) = −2}`.

`L ↦ complement` (here: negating the boolean list) is an involution on deals, so
`Σ V(L,R) = Σ V(R,L)`; hence `2 Σ V(L,R) = Σ (V(L,R) + V(R,L))`, and each term is `0` or `−2`
by the lead lemma.
-/

namespace Whist

/-! ## The deal enumeration is faithful. -/

theorem mem_boolLists : ∀ {k : Nat} {d : List Bool}, d ∈ boolLists k ↔ d.length = k
  | 0, d => by cases d <;> simp [boolLists]
  | k + 1, d => by
    cases d with
    | nil => simp [boolLists]
    | cons x d => cases x <;> simp [boolLists, mem_boolLists]

theorem nodup_boolLists : ∀ k, (boolLists k).Nodup
  | 0 => by simp [boolLists]
  | k + 1 => by
    simp only [boolLists]
    rw [List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun a b hab h => hab (List.cons.inj h).2) (nodup_boolLists k),
      List.Pairwise.map _ (fun a b hab h => hab (List.cons.inj h).2) (nodup_boolLists k), ?_⟩
    simp

/-- Deals of `1..2n` are exactly the boolean lists of length `2n` with `n` entries `true`
(each listed once). -/
theorem mem_deals {n : Nat} {d : List Bool} :
    d ∈ deals n ↔ d.length = 2 * n ∧ d.count true = n := by
  simp [deals, mem_boolLists]

theorem nodup_deals (n : Nat) : (deals n).Nodup := (nodup_boolLists _).filter _

theorem length_cardsOf (p : Bool) : ∀ (s : Nat) (d : List Bool),
    (cardsOf p s d).length = d.count p
  | _, [] => rfl
  | s, x :: xs => by
    by_cases h : x = p
    · simp [cardsOf, h, length_cardsOf p (s + 1) xs]
    · simp [cardsOf, h, length_cardsOf p (s + 1) xs]

theorem mem_cardsOf {p : Bool} : ∀ {s : Nat} {d : List Bool} {c : Nat},
    c ∈ cardsOf p s d ↔ s ≤ c ∧ c < s + d.length ∧ d[c - s]? = some p
  | _, [], c => by simp [cardsOf]
  | s, x :: xs, c => by
    have ih := @mem_cardsOf p (s + 1) xs c
    by_cases hc : c = s
    · subst hc
      have : c ∉ cardsOf p (c + 1) xs := fun h => by have := (ih.1 h).1; omega
      by_cases h : x = p <;> simp [cardsOf, h, this]
    · rcases Nat.lt_or_gt_of_ne hc with e | e
      · by_cases h : x = p <;> simp [cardsOf, h, hc, ih] <;> omega
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt e
        have e1 : s + m + 1 - s = m + 1 := by omega
        have e2 : s + m + 1 - (s + 1) = m := by omega
        rw [e2] at ih
        rw [e1, List.getElem?_cons_succ, List.length_cons]
        by_cases hq : xs[m]? = some p
        · by_cases h : x = p <;> simp [cardsOf, h, ih, hq, hc] <;> omega
        · by_cases h : x = p <;> simp [cardsOf, h, ih, hq, hc]

theorem nodup_cardsOf (p : Bool) : ∀ (s : Nat) (d : List Bool), (cardsOf p s d).Nodup
  | _, [] => List.nodup_nil
  | s, x :: xs => by
    by_cases h : x = p
    · simp only [cardsOf, h, ite_true]
      refine List.nodup_cons.2 ⟨fun hm => ?_, nodup_cardsOf p (s + 1) xs⟩
      have := (mem_cardsOf.1 hm).1; omega
    · simp only [cardsOf, h, ite_false]; exact nodup_cardsOf p (s + 1) xs

/-- In a deal of `1..2n`, both hands have `n` distinct cards, they are disjoint, and together
they are `{1..2n}`. -/
theorem good_of_mem_deals {n : Nat} {d : List Bool} (hd : d ∈ deals n) :
    Good n (leaderHand d) (followerHand d) ∧
      ∀ c, (c ∈ leaderHand d ∨ c ∈ followerHand d) ↔ 1 ≤ c ∧ c ≤ 2 * n := by
  obtain ⟨hlen, hcnt⟩ := mem_deals.1 hd
  have hsum : d.count true + d.count false = d.length := by
    clear hd hlen hcnt
    induction d with
    | nil => rfl
    | cons x xs ih => cases x <;> simp <;> omega
  refine ⟨⟨?_, ?_, nodup_cardsOf _ _ _, nodup_cardsOf _ _ _, ?_⟩, ?_⟩
  · simp [leaderHand, length_cardsOf, hcnt]
  · simp [followerHand, length_cardsOf]; omega
  · intro c h1 h2
    rw [leaderHand, mem_cardsOf] at h1
    rw [followerHand, mem_cardsOf] at h2
    rw [h1.2.2] at h2; simp at h2
  · intro c
    simp only [leaderHand, followerHand, mem_cardsOf]
    constructor
    · rintro (h | h) <;> omega
    · intro hc
      have hlt : c - 1 < d.length := by omega
      cases e : d[c - 1] with
      | true => left; refine ⟨by omega, by omega, ?_⟩; simp [hlt, e]
      | false => right; refine ⟨by omega, by omega, ?_⟩; simp [hlt, e]

/-! ## Complementing a deal swaps the hands. -/

theorem cardsOf_map_not (p : Bool) : ∀ (s : Nat) (d : List Bool),
    cardsOf p s (d.map not) = cardsOf (!p) s d
  | _, [] => rfl
  | s, x :: xs => by
    cases x <;> cases p <;> simp [cardsOf, cardsOf_map_not _ (s + 1) xs]

theorem leaderHand_map_not (d : List Bool) : leaderHand (d.map not) = followerHand d :=
  cardsOf_map_not true 1 d

theorem followerHand_map_not (d : List Bool) : followerHand (d.map not) = leaderHand d :=
  cardsOf_map_not false 1 d

theorem count_true_map_not (d : List Bool) :
    (d.map not).count true + d.count true = d.length := by
  induction d with
  | nil => rfl
  | cons x xs ih => cases x <;> simp at ih ⊢ <;> omega

/-- Summing over all boolean lists is invariant under negating them. -/
theorem sum_boolLists_map_not : ∀ (k : Nat) (G : List Bool → Int),
    ((boolLists k).map G).sum = ((boolLists k).map (fun d => G (d.map not))).sum
  | 0, G => rfl
  | k + 1, G => by
    have h1 := sum_boolLists_map_not k (fun d => G (true :: d))
    have h2 := sum_boolLists_map_not k (fun d => G (false :: d))
    simp only [boolLists, List.map_append, List.map_map, List.sum_append, Function.comp_def,
      List.map_cons, Bool.not_true, Bool.not_false] at h1 h2 ⊢
    omega

theorem sum_filter {α} (l : List α) (p : α → Bool) (F : α → Int) :
    ((l.filter p).map F).sum = (l.map (fun d => if p d then F d else 0)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h, ih]

theorem sum_map_add {α} (l : List α) (F G : α → Int) :
    (l.map F).sum + (l.map G).sum = (l.map (fun d => F d + G d)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega

theorem sum_indicator {α} (l : List α) (q : α → Bool) (c : Int) :
    (l.map (fun d => if q d then c else 0)).sum = c * ((l.filter q).length : Int) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases h : q x
    · simp [h, ih, Int.mul_add, Int.add_comm]
    · simp [h, ih]

/-- `Σ_deals V(L,R) = Σ_deals V(R,L)` (complementation is an involution on deals). -/
theorem dealSum_swap (n : Nat) :
    dealSum n = ((deals n).map fun d => V n (followerHand d) (leaderHand d)).sum := by
  unfold dealSum deals
  rw [sum_filter, sum_filter, sum_boolLists_map_not]
  congr 1
  apply List.map_congr_left
  intro d hd
  have hl := mem_boolLists.1 hd
  have hc := count_true_map_not d
  rw [leaderHand_map_not, followerHand_map_not]
  have e : (d.map not).count true = n ↔ d.count true = n := by omega
  simp [e]

/-- **Averaging identity.**
`Σ_{L ⊆ {1..2n}, |L| = n} V(L, Lᶜ) = −#{deals with V(L, Lᶜ) + V(Lᶜ, L) = −2}`. -/
theorem averaging (n : Nat) :
    dealSum n = -(((deals n).filter fun d =>
      V n (leaderHand d) (followerHand d) + V n (followerHand d) (leaderHand d) == -2).length
        : Int) := by
  have h2 : 2 * dealSum n = ((deals n).map fun d =>
      V n (leaderHand d) (followerHand d) + V n (followerHand d) (leaderHand d)).sum := by
    rw [← sum_map_add, ← dealSum_swap]; unfold dealSum; omega
  have h3 : ((deals n).map fun d =>
      V n (leaderHand d) (followerHand d) + V n (followerHand d) (leaderHand d)) =
      ((deals n).map fun d =>
        if (V n (leaderHand d) (followerHand d) + V n (followerHand d) (leaderHand d) == -2)
        then -2 else 0) := by
    apply List.map_congr_left
    intro d hd
    rcases lead_lemma (good_of_mem_deals hd).1 with h | h <;> simp [h]
  rw [h3, sum_indicator] at h2
  omega

end Whist
