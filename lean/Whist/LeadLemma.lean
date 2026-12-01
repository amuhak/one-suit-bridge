import Whist.MaxMin

/-!
# The lead lemma and card monotonicity, for all `n`

* `V_add_V_le` : `V(L,R) + V(R,L) ≤ 0`   (having the lead never helps)
* `mono`       : raising a card never lowers its holder's value (leading or following)
* `V_add_V_ge` : `V(L,R) + V(R,L) ≥ -2`  (having the lead costs at most one trick)
* `lead_lemma` : `V(L,R) + V(R,L) ∈ {0, -2}`

Hypotheses (`Good n L R`): both hands have `n` cards, no hand repeats a card, and the
hands are disjoint.
-/

namespace Whist

/-- A legal position with `n` cards in each hand. -/
structure Good (n : Nat) (L R : List Nat) : Prop where
  lenL : L.length = n
  lenR : R.length = n
  nodupL : L.Nodup
  nodupR : R.Nodup
  disj : ∀ a ∈ L, a ∉ R

theorem Good.symm {n L R} (h : Good n L R) : Good n R L :=
  ⟨h.lenR, h.lenL, h.nodupR, h.nodupL, fun b hb ha => h.disj b ha hb⟩

theorem Good.erase {n L R a b} (h : Good (n + 1) L R) (ha : a ∈ L) (hb : b ∈ R) :
    Good n (L.erase a) (R.erase b) where
  lenL := by rw [List.length_erase_of_mem ha, h.lenL]; rfl
  lenR := by rw [List.length_erase_of_mem hb, h.lenR]; rfl
  nodupL := h.nodupL.erase a
  nodupR := h.nodupR.erase b
  disj := fun c hc hc' => h.disj c (List.mem_of_mem_erase hc) (List.mem_of_mem_erase hc')

theorem Good.ne_nil_left {n L R} (h : Good (n + 1) L R) : L ≠ [] := by
  intro e; have := h.lenL; simp [e] at this

theorem Good.ne_nil_right {n L R} (h : Good (n + 1) L R) : R ≠ [] := h.symm.ne_nil_left

theorem Good.ne {n L R a b} (h : Good n L R) (ha : a ∈ L) (hb : b ∈ R) : a ≠ b := by
  rintro rfl; exact h.disj a ha hb

/-- Entry of the payoff matrix: leader (holding `L`) plays `a`, follower (holding `R`)
plays `b`. -/
def pay (n : Nat) (L R : List Nat) (a b : Nat) : Int :=
  if a > b then 1 + V n (L.erase a) (R.erase b) else -1 - V n (R.erase b) (L.erase a)

theorem V_succ (n : Nat) (L R : List Nat) :
    V (n + 1) L R = maxOver (fun a => minOver (fun b => pay n L R a b) R) L := rfl

/-- With distinct cards the two players' payoff matrices are negatives of each other. -/
theorem pay_swap {n L R a b} (hab : a ≠ b) : pay n R L b a = - pay n L R a b := by
  unfold pay
  by_cases h : a > b
  · rw [ite_eq_right (by omega), ite_eq_left h]; omega
  · rw [ite_eq_left (by omega), ite_eq_right h]; omega

/-! ## Having the lead never helps: `V(L,R) + V(R,L) ≤ 0` (max-min ≤ min-max). -/

theorem V_add_V_le {n L R} (h : Good n L R) : V n L R + V n R L ≤ 0 := by
  cases n with
  | zero => simp [V]
  | succ n =>
    rw [V_succ, V_succ]
    obtain ⟨b, hb, eb⟩ := maxOver_mem (f := fun b => minOver (fun a => pay n R L b a) L)
      h.ne_nil_right
    obtain ⟨a, ha, ea⟩ := maxOver_mem (f := fun a => minOver (fun b => pay n L R a b) R)
      h.ne_nil_left
    rw [eb, ea]
    have h1 := minOver_le (f := fun b => pay n L R a b) hb
    have h2 := minOver_le (f := fun a => pay n R L b a) ha
    have h3 := pay_swap (n := n) (L := L) (R := R) (h.ne ha hb)
    omega

/-! ## Parity: `V n L R ≡ n (mod 2)`. -/

theorem V_parity : ∀ {n L R}, L.length = n → R.length = n → ∃ k : Int, V n L R = n - 2 * k
  | 0, _, _, _, _ => ⟨0, by simp [V]⟩
  | n + 1, L, R, hL, hR => by
    have hL0 : L ≠ [] := by intro e; simp [e] at hL
    have hR0 : R ≠ [] := by intro e; simp [e] at hR
    rw [V_succ]
    obtain ⟨a, ha, ea⟩ := maxOver_mem (f := fun a => minOver (fun b => pay n L R a b) R) hL0
    obtain ⟨b, hb, eb⟩ := minOver_mem (f := fun b => pay n L R a b) hR0
    rw [ea, eb]
    have hLe : (L.erase a).length = n := by rw [List.length_erase_of_mem ha, hL]; rfl
    have hRe : (R.erase b).length = n := by rw [List.length_erase_of_mem hb, hR]; rfl
    unfold pay
    split
    · obtain ⟨k, hk⟩ := V_parity hLe hRe
      exact ⟨k, by rw [hk]; push_cast; omega⟩
    · obtain ⟨k, hk⟩ := V_parity hRe hLe
      exact ⟨n + 1 - k, by rw [hk]; push_cast; omega⟩

/-! ## Invariance under reordering the hands. -/

theorem V_perm : ∀ {n L R L' R'}, L.Perm L' → R.Perm R' → V n L R = V n L' R'
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, L, R, L', R', hL, hR => by
    rw [V_succ, V_succ]
    refine maxOver_congr (fun a => hL.mem_iff) (fun a _ => ?_)
    refine minOver_congr (fun b => hR.mem_iff) (fun b _ => ?_)
    unfold pay
    rw [V_perm (hL.erase a) (hR.erase b), V_perm (hR.erase b) (hL.erase a)]

/-! ## Card monotonicity and "the lead costs at most one trick", by joint induction.

`Mono n`: replacing a card `x` of `L` by a higher card `y` (held by nobody) does not lower
`V(L,R)` (holder leads) and does not raise `V(R,L)` (holder follows). -/

def Mono (n : Nat) : Prop :=
  ∀ L R x y, Good n L R → x ∈ L → x < y → y ∉ L → y ∉ R →
    V n L R ≤ V n (y :: L.erase x) R ∧ V n R (y :: L.erase x) ≤ V n R L

def LeadCost (n : Nat) : Prop := ∀ L R, Good n L R → -2 ≤ V n L R + V n R L

theorem mono_succ {n} (hm : Mono n) (hc : LeadCost n) : Mono (n + 1) := by
  intro L R x y h hx hxy hyL hyR
  -- `φ a = if a = x then y else a` : the card that replaces `a`
  have hφ : ∀ a ∈ L, (if a = x then y else a) ∈ y :: L.erase x := by
    intro a ha
    by_cases e : a = x
    · simp [e]
    · rw [ite_eq_right e]; exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne e).2 ha)
  -- entrywise comparison of the payoff matrices
  have key : ∀ a ∈ L, ∀ b ∈ R,
      pay n L R a b ≤ pay n (y :: L.erase x) R (if a = x then y else a) b ∧
      pay n R (y :: L.erase x) b (if a = x then y else a) ≤ pay n R L b a := by
    intro a ha b hb
    have hge := h.erase ha hb
    have hby : b ≠ y := by rintro rfl; exact hyR hb
    by_cases e : a = x
    · subst e
      rw [ite_eq_left rfl]
      have hE : (y :: L.erase a).erase y = L.erase a := List.erase_cons_head y _
      have := hc _ _ hge
      unfold pay; rw [hE]
      constructor
      · by_cases h1 : a > b
        · rw [ite_eq_left h1, ite_eq_left (by omega)]; omega
        · rw [ite_eq_right h1]; split <;> omega
      · by_cases h1 : b > y
        · rw [ite_eq_left h1, ite_eq_left (by omega)]; omega
        · rw [ite_eq_right h1]; split <;> omega
    · rw [ite_eq_right e]
      have hay : a ≠ y := by rintro rfl; exact hyL ha
      have hE : (y :: L.erase x).erase a = y :: (L.erase a).erase x := by
        rw [List.erase_cons_tail (by simpa using fun h => hay h.symm), List.erase_comm]
      obtain ⟨m1, m2⟩ := hm _ _ x y hge ((List.mem_erase_of_ne (Ne.symm e)).2 hx) hxy
        (fun h' => hyL (List.mem_of_mem_erase h')) (fun h' => hyR (List.mem_of_mem_erase h'))
      unfold pay; rw [hE]
      constructor
      · split <;> omega
      · split <;> omega
  constructor
  · rw [V_succ, V_succ]
    refine maxOver_le_maxOver h.ne_nil_left (fun a ha => ⟨_, hφ a ha, ?_⟩)
    exact minOver_le_minOver h.ne_nil_right (fun b hb => ⟨b, hb, (key a ha b hb).1⟩)
  · rw [V_succ, V_succ]
    refine maxOver_le_maxOver h.ne_nil_right (fun b hb => ⟨b, hb, ?_⟩)
    exact minOver_le_minOver h.ne_nil_left (fun a ha => ⟨_, hφ a ha, (key a ha b hb).2⟩)

/-- Lead your lowest card `l`: against every reply `b` this is at most one trick worse than
any other lead `a` (by monotonicity, the remaining hand `L − l` beats `L − a`). -/
theorem leadCost_succ {n} (hm : Mono n) : LeadCost (n + 1) := by
  intro L R h
  obtain ⟨l, hl, hmin⟩ := exists_least h.ne_nil_left
  have key : ∀ a ∈ L, ∀ b ∈ R, -2 ≤ pay n L R l b + pay n R L b a := by
    intro a ha b hb
    have hab := h.ne ha hb
    by_cases e : a = l
    · subst e; rw [pay_swap hab]; omega
    · have hla : l < a := by have := hmin a ha; omega
      have hge := h.erase ha hb
      have hlb : l ≠ b := h.ne hl hb
      obtain ⟨m1, m2⟩ := hm _ _ l a hge ((List.mem_erase_of_ne (Ne.symm e)).2 hl) hla
        h.nodupL.not_mem_erase (fun h' => h.disj a ha (List.mem_of_mem_erase h'))
      have hp : (a :: (L.erase a).erase l).Perm (L.erase l) := by
        rw [List.erase_comm]
        exact (List.perm_cons_erase ((List.mem_erase_of_ne e).2 ha)).symm
      rw [V_perm hp (List.Perm.refl _)] at m1
      rw [V_perm (List.Perm.refl _) hp] at m2
      have ub := V_add_V_le (h.erase hl hb)
      unfold pay
      by_cases h1 : l > b
      · rw [ite_eq_left h1, ite_eq_right (by omega)]; omega
      · rw [ite_eq_right h1]
        by_cases h2 : b > a
        · rw [ite_eq_left h2]; omega
        · rw [ite_eq_right h2]; omega
  rw [V_succ, V_succ]
  obtain ⟨b, hb, eb⟩ := minOver_mem (f := fun b => pay n L R l b) h.ne_nil_right
  obtain ⟨a, ha, ea⟩ := minOver_mem (f := fun a => pay n R L b a) h.ne_nil_left
  have h1 := le_maxOver (f := fun a => minOver (fun b => pay n L R a b) R) hl
  have h2 := le_maxOver (f := fun b => minOver (fun a => pay n R L b a) L) hb
  have := key a ha b hb
  omega

theorem mono_and_leadCost : ∀ n, Mono n ∧ LeadCost n
  | 0 => ⟨fun _ _ _ _ _ _ _ _ _ => by simp [V], fun _ _ _ => by simp [V]⟩
  | n + 1 =>
    have ih := mono_and_leadCost n
    ⟨mono_succ ih.1 ih.2, leadCost_succ ih.1⟩

/-- **Card monotonicity.** Replacing `x ∈ L` by a higher card `y` held by nobody never
lowers the holder's value, whether the holder leads or follows. -/
theorem mono {n L R x y} (h : Good n L R) (hx : x ∈ L) (hxy : x < y) (hyL : y ∉ L)
    (hyR : y ∉ R) : V n L R ≤ V n (y :: L.erase x) R ∧ V n R (y :: L.erase x) ≤ V n R L :=
  (mono_and_leadCost n).1 L R x y h hx hxy hyL hyR

/-- Having the lead costs at most one trick. -/
theorem V_add_V_ge {n L R} (h : Good n L R) : -2 ≤ V n L R + V n R L :=
  (mono_and_leadCost n).2 L R h

/-- **Lead lemma.** `V(L,R) + V(R,L) ∈ {0, -2}`. -/
theorem lead_lemma {n L R} (h : Good n L R) :
    V n L R + V n R L = 0 ∨ V n L R + V n R L = -2 := by
  have h1 := V_add_V_le h
  have h2 := V_add_V_ge h
  obtain ⟨k, hk⟩ := V_parity h.lenL h.lenR
  obtain ⟨k', hk'⟩ := V_parity h.lenR h.lenL
  omega

end Whist
