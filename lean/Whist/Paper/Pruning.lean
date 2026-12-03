import Whist.LeadLemma
import Whist.Fast

/-!
# Report Lemma 2.1: which card to play

> When winning a trick, it is optimal to use the lowest card that beats the opponent's card.
> Similarly, when losing a trick, it is optimal to use the lowest card available.

Formalised for the follower (second player) in terms of the payoff matrix
`pay n L R a b` (leader's payoff when the leader plays `a ∈ L` and the follower replies
`b ∈ R`; the follower minimises it), and, for the leader, as: cards of a run (no card of
either hand strictly between them) are interchangeable leads.
-/

namespace Whist.Paper.Pruning

open Whist

/-- Swapping which of `b < b'` stays in a hand: `b' :: (R − b') − b ~ R − b`. -/
private theorem swap_perm {R : List Nat} {b b' : Nat} (hb' : b' ∈ R)
    (hne : b ≠ b') : (b' :: (R.erase b').erase b).Perm (R.erase b) := by
  rw [List.erase_comm]
  exact (List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hne)).2 hb')).symm

/-- **Winning, follower.** If the follower wins with `b` and with a higher card `b'`, the
lower winning card is at least as good for the follower (the leader's payoff is no larger). -/
theorem follower_win {n L R a b b'} (h : Good (n + 1) L R) (ha : a ∈ L) (hb : b ∈ R)
    (hb' : b' ∈ R) (hab : a < b) (hbb' : b < b') : pay n L R a b ≤ pay n L R a b' := by
  have hne : b ≠ b' := by omega
  have hg := h.symm.erase hb' ha
  have hbS : b ∈ R.erase b' := (List.mem_erase_of_ne hne).2 hb
  obtain ⟨m1, -⟩ := mono hg hbS hbb' h.nodupR.not_mem_erase
    (fun h' => h.disj _ (List.mem_of_mem_erase h') hb')
  rw [V_perm (swap_perm hb' hne) (List.Perm.refl _)] at m1
  unfold pay
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

/-- **Losing, follower.** If the follower loses the trick either way, his lower card `b` is
at least as good as `b'`. -/
theorem follower_lose {n L R a b b'} (h : Good (n + 1) L R) (ha : a ∈ L) (hb : b ∈ R)
    (hb' : b' ∈ R) (hbb' : b ≤ b') (hb'a : b' < a) : pay n L R a b ≤ pay n L R a b' := by
  rcases Nat.eq_or_lt_of_le hbb' with rfl | hlt
  · exact Int.le_refl _
  have hne : b ≠ b' := by omega
  have hg := h.erase ha hb'
  have hbS : b ∈ R.erase b' := (List.mem_erase_of_ne hne).2 hb
  obtain ⟨-, m2⟩ := mono hg.symm hbS hlt h.nodupR.not_mem_erase
    (fun h' => h.disj _ (List.mem_of_mem_erase h') hb')
  rw [V_perm (List.Perm.refl _) (swap_perm hb' hne)] at m2
  unfold pay
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  omega


/-- **Lemma 2.1 (follower, combined).** Let `m` be the follower's lowest card.

* If the follower can beat the lead `a`, with `c` his lowest card above `a`, his optimal
  value is `min (pay a m) (pay a c)`: lose cheaply with `m`, or win cheaply with `c`.
* If every card of `R` is below `a`, his optimal value is `pay a m`. -/
theorem follower_opt_win {n L R a m c} (h : Good (n + 1) L R) (ha : a ∈ L)
    (hm : m ∈ R) (hmin : ∀ x ∈ R, m ≤ x) (hc : c ∈ R) (hac : a < c)
    (hcmin : ∀ x ∈ R, a < x → c ≤ x) :
    minOver (fun b => pay n L R a b) R = min (pay n L R a m) (pay n L R a c) := by
  obtain ⟨b, hb, eb⟩ := minOver_mem (f := fun b => pay n L R a b) h.ne_nil_right
  have h1 := minOver_le (f := fun b => pay n L R a b) hm
  have h2 := minOver_le (f := fun b => pay n L R a b) hc
  have hba : b ≠ a := (h.ne ha hb).symm
  have : min (pay n L R a m) (pay n L R a c) ≤ pay n L R a b := by
    by_cases hab : a < b
    · rcases Nat.eq_or_lt_of_le (hcmin b hb hab) with e | lt
      · subst e; exact Int.min_le_right _ _
      · exact Int.le_trans (Int.min_le_right _ _) (follower_win h ha hc hb hac lt)
    · exact Int.le_trans (Int.min_le_left _ _)
        (follower_lose h ha hm hb (hmin b hb) (by omega))
  show _ = _
  omega

/-- Follower cannot win: his optimal value is `pay a m` for his lowest card `m`. -/
theorem follower_opt_lose {n L R a m} (h : Good (n + 1) L R) (ha : a ∈ L)
    (hm : m ∈ R) (hmin : ∀ x ∈ R, m ≤ x) (hlow : ∀ x ∈ R, x < a) :
    minOver (fun b => pay n L R a b) R = pay n L R a m := by
  obtain ⟨b, hb, eb⟩ := minOver_mem (f := fun b => pay n L R a b) h.ne_nil_right
  have h1 := minOver_le (f := fun b => pay n L R a b) hm
  have := follower_lose h ha hm hb (hmin b hb) (hlow b hb)
  omega

/-! ## Leading from a run -/

/-- Core of the run lemma: `c` and `a < c` are interchangeable when no remaining card lies
strictly between them, whichever side is to lead. -/
private theorem V_swap {n M R' a c} (haM : a ∉ M) (hcM : c ∉ M) (haR : a ∉ R') (hcR : c ∉ R')
    (hac : a < c) (gap : ∀ x, x ∈ M ∨ x ∈ R' → ¬ (a < x ∧ x < c)) :
    V n (c :: M) R' = V n (a :: M) R' ∧ V n R' (c :: M) = V n R' (a :: M) := by
  let f : Nat → Nat := fun x => if x = c then a else x
  have hM : M.map f = M := by
    rw [List.map_congr_left (g := id) (fun x hx => by
      have : x ≠ c := fun e => hcM (e ▸ hx)
      simp [f, this]), List.map_id]
  have hR : R'.map f = R' := by
    rw [List.map_congr_left (g := id) (fun x hx => by
      have : x ≠ c := fun e => hcR (e ▸ hx)
      simp [f, this]), List.map_id]
  have hL : (c :: M).map f = a :: M := by simp [f, hM]
  have hf : ∀ x, (x ∈ c :: M ∨ x ∈ R') → ∀ y, (y ∈ c :: M ∨ y ∈ R') → x < y → f x < f y := by
    intro x hx y hy hxy
    have hx' : x = c ∨ x ∈ M ∨ x ∈ R' := by
      rcases hx with hx | hx
      · rcases List.mem_cons.1 hx with e | e <;> simp [e]
      · simp [hx]
    have hy' : y = c ∨ y ∈ M ∨ y ∈ R' := by
      rcases hy with hy | hy
      · rcases List.mem_cons.1 hy with e | e <;> simp [e]
      · simp [hy]
    by_cases ex : x = c
    · have : y ≠ c := by omega
      simp only [f, ite_eq_left ex, ite_eq_right this]; omega
    · by_cases ey : y = c
      · have hxa : x ≠ a := by
          rintro rfl
          rcases hx' with h | h | h
          · exact ex h
          · exact haM h
          · exact haR h
        have hg := gap x (by
          rcases hx' with h | h | h
          · exact absurd h ex
          · exact Or.inl h
          · exact Or.inr h)
        simp only [f, ite_eq_left ey, ite_eq_right ex]; omega
      · simp only [f, ite_eq_right ex, ite_eq_right ey]; exact hxy
  constructor
  · have := V_map (n := n) f (L := c :: M) (R := R') hf
    rw [hL, hR] at this; exact this.symm
  · have := V_map (n := n) f (L := R') (R := c :: M) (fun x hx y hy => hf x hx.symm y hy.symm)
    rw [hL, hR] at this; exact this.symm

/-- **Lemma 2.1 (leader).** Two leads `a < c` from the same run, i.e. with no card of either
hand strictly between them, are equivalent against every reply. -/
theorem leader_run {n L R a c} (h : Good (n + 1) L R) (ha : a ∈ L) (hc : c ∈ L) (hac : a < c)
    (gap : ∀ x, (x ∈ L ∨ x ∈ R) → ¬ (a < x ∧ x < c)) :
    ∀ b ∈ R, pay n L R a b = pay n L R c b := by
  intro b hb
  have hac' : a ≠ c := by omega
  have hca : (L.erase a).Perm (c :: (L.erase a).erase c) :=
    List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hac')).2 hc)
  have hac2 : (L.erase c).Perm (a :: (L.erase a).erase c) := by
    rw [List.erase_comm]
    exact List.perm_cons_erase ((List.mem_erase_of_ne hac').2 ha)
  have hcM : c ∉ (L.erase a).erase c := (h.nodupL.erase a).not_mem_erase
  have haM : a ∉ (L.erase a).erase c := by
    rw [List.erase_comm]; exact (h.nodupL.erase c).not_mem_erase
  have haR : a ∉ R.erase b := fun h' => h.disj a ha (List.mem_of_mem_erase h')
  have hcR : c ∉ R.erase b := fun h' => h.disj c hc (List.mem_of_mem_erase h')
  have hbL : b ≠ a := (h.ne ha hb).symm
  have hbc : b ≠ c := (h.ne hc hb).symm
  have hgb := gap b (Or.inr hb)
  have gap' : ∀ x, x ∈ (L.erase a).erase c ∨ x ∈ R.erase b → ¬ (a < x ∧ x < c) := by
    intro x hx
    apply gap
    rcases hx with hx | hx
    · exact Or.inl (List.mem_of_mem_erase (List.mem_of_mem_erase hx))
    · exact Or.inr (List.mem_of_mem_erase hx)
  obtain ⟨s1, s2⟩ := V_swap (n := n) haM hcM haR hcR hac gap'
  have e1 : V n (L.erase a) (R.erase b) = V n (L.erase c) (R.erase b) := by
    rw [V_perm hca (List.Perm.refl _), V_perm hac2 (List.Perm.refl _), s1]
  have e2 : V n (R.erase b) (L.erase a) = V n (R.erase b) (L.erase c) := by
    rw [V_perm (List.Perm.refl _) hca, V_perm (List.Perm.refl _) hac2, s2]
  unfold pay
  by_cases hba : a > b
  · rw [ite_eq_left hba, ite_eq_left (by omega), e1]
  · rw [ite_eq_right hba, ite_eq_right (by omega), e2]

/-- Consequently the follower's optimal reply value is the same against `a` and `c`. -/
theorem leader_run_value {n L R a c} (h : Good (n + 1) L R) (ha : a ∈ L) (hc : c ∈ L)
    (hac : a < c) (gap : ∀ x, (x ∈ L ∨ x ∈ R) → ¬ (a < x ∧ x < c)) :
    minOver (fun b => pay n L R a b) R = minOver (fun b => pay n L R c b) R :=
  minOver_congr (fun _ => Iff.rfl) (fun b hb => leader_run h ha hc hac gap b hb)

end Whist.Paper.Pruning
