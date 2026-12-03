import Whist.W91.Main

/-!
# Wästlund §7: Five-card (Theorem 7.2) and the normal strategy in Generalized Greedy Whist (7.1)

J. Wästlund, *A solution of two-person single-suit whist*, Electron. J. Combin. 12 (2005), #R43.

**Five-card** (pp. 2-3). Each player holds `n` cards of one suit; the second player must beat the
card led if he can (the *greedy rule*, not necessarily with the cheapest card); the winner of a
trick leads the next; the winner of the game is whoever takes the last trick.
`Wins n L R` is the minimax predicate "the player on lead, holding `L` against `R`, wins". Its
base case `Wins 0 _ _ = True` says that after the last trick the player "on lead" is the
winner of that trick. West is `leaderHand d`, East is `followerHand d` for a deal `d`
(`Whist/Deals.lean`), and `tr A = ∑ A_ii` is `trace n d`.

* `theorem_7_2` (p. 12): fully proved, directly (without 7.1), by induction on `n`.
* `theorem_7_1` (p. 11): the game, the lattice `L_n` and the normal strategy are defined below
  (in the matrix-index form of `Whist/W91/Game.lean`); the theorem is fully proved. The core is
  `saddle`: mutual normal play has an outcome `Ω` such that every West-normal play is `≥ Ω` and
  every East-normal play is `≤ Ω` in `L_n`. It is proved via the *suffix scores* `sig N m y`
  (West's net tricks over the last `m` tricks): `famW` shows that for `u ≡ m (mod 2)`, West's
  normal strategy guarantees `sig ≥ u` as soon as `T_{κ_W(u)} ≥ 0` (West on lead) resp.
  `T_{κ_E(u)} > 0` (East on lead), by induction using the three one-trick transitions `HT1`
  (normal lead), `HT2` (East leads a card West cannot beat), `HT3` (West takes cheaply); the
  East side follows by swapping the hands (`Reach_swap`, `T_swap`, `dichW`, `dichE`); the
  order of `L_n` is recovered from the suffix scores in `LnLE_of_counts`. This replaces
  Wästlund's Theorem 6.1 + chain argument.
-/

namespace Whist.Paper.FiveCard
open Whist Whist.W91

/-- The greedy rule (p. 3): when `a` is led against the hand `R`, the reply `b` must beat `a`
if some card of `R` does. -/
def Legal (a : ℕ) (R : List ℕ) (b : ℕ) : Prop := (∃ c ∈ R, a < c) → a < b

/-- **Five-card.** `Wins n L R` : the player on lead, holding the `n` cards `L` against the
`n` cards `R`, has a winning strategy (he takes the last trick). He leads `a ∈ L`; the other
player answers with any `b ∈ R` allowed by the greedy rule; the higher card wins the trick and
leads next. After the last trick the "player on lead" is its winner (`Wins 0 _ _ = True`). -/
def Wins : ℕ → List ℕ → List ℕ → Prop
  | 0, _, _ => True
  | n + 1, L, R => ∃ a ∈ L, ∀ b ∈ R, Legal a R b →
      if b < a then Wins n (L.erase a) (R.erase b) else ¬ Wins n (R.erase b) (L.erase a)

theorem Wins_map (f : ℕ → ℕ) : ∀ {n : ℕ} {L R : List ℕ},
    (∀ x, x ∈ L ∨ x ∈ R → ∀ y, y ∈ L ∨ y ∈ R → x < y → f x < f y) →
    (Wins n (L.map f) (R.map f) ↔ Wins n L R)
  | 0, _, _, _ => Iff.rfl
  | n + 1, L, R, hf => by
    have key : ∀ x, x ∈ L ∨ x ∈ R → ∀ y, y ∈ L ∨ y ∈ R → (f x < f y ↔ x < y) := by
      intro x hx y hy
      refine ⟨fun h => ?_, hf x hx y hy⟩
      rcases Nat.lt_trichotomy x y with h' | h' | h'
      · exact h'
      · subst h'; omega
      · have := hf y hy x hx h'; omega
    have inj : ∀ x, x ∈ L ∨ x ∈ R → ∀ y, y ∈ L ∨ y ∈ R → f x = f y → x = y := by
      intro x hx y hy e
      rcases Nat.lt_trichotomy x y with h | h | h
      · have := hf x hx y hy h; omega
      · exact h
      · have := hf y hy x hx h; omega
    unfold Wins
    have pt : ∀ a ∈ L, (∀ b ∈ R.map f, Legal (f a) (R.map f) b →
        if b < f a then Wins n ((L.map f).erase (f a)) ((R.map f).erase b)
        else ¬ Wins n ((R.map f).erase b) ((L.map f).erase (f a))) ↔
        (∀ b ∈ R, Legal a R b →
        if b < a then Wins n (L.erase a) (R.erase b) else ¬ Wins n (R.erase b) (L.erase a)) := by
      intro a ha
      simp only [List.forall_mem_map]
      refine forall_congr' (fun b => forall_congr' fun hb => ?_)
      have hLe : (L.map f).erase (f a) = (L.erase a).map f :=
        erase_map_of_inj f a L (fun x hx => inj x (.inl hx) a (.inl ha))
      have hRe : (R.map f).erase (f b) = (R.erase b).map f :=
        erase_map_of_inj f b R (fun x hx => inj x (.inr hx) b (.inr hb))
      have hsub : ∀ x, x ∈ L.erase a ∨ x ∈ R.erase b → x ∈ L ∨ x ∈ R := by
        rintro x (h | h)
        · exact .inl (List.mem_of_mem_erase h)
        · exact .inr (List.mem_of_mem_erase h)
      have h1 := Wins_map f (n := n) (L := L.erase a) (R := R.erase b)
        (fun x hx y hy => hf x (hsub x hx) y (hsub y hy))
      have h2 := Wins_map f (n := n) (L := R.erase b) (R := L.erase a)
        (fun x hx y hy => hf x (hsub x hx.symm) y (hsub y hy.symm))
      have hleg : Legal (f a) (R.map f) (f b) ↔ Legal a R b := by
        unfold Legal
        rw [key a (.inl ha) b (.inr hb)]
        constructor
        · intro h ⟨c, hc, hac⟩
          exact h ⟨f c, List.mem_map_of_mem hc, (key a (.inl ha) c (.inr hc)).2 hac⟩
        · intro h ⟨c', hc', hac⟩
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
          exact h ⟨c, hc, (key a (.inl ha) c (.inr hc)).1 hac⟩
      rw [hleg, hLe, hRe]
      refine imp_congr_right fun _ => ?_
      by_cases hba : b < a
      · rw [ite_eq_left ((key b (.inr hb) a (.inl ha)).2 hba), ite_eq_left hba, h1]
      · rw [ite_eq_right (fun h => hba ((key b (.inr hb) a (.inl ha)).1 h)), ite_eq_right hba, h2]
    constructor
    · rintro ⟨_, ha, h⟩
      obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
      exact ⟨a, ha', (pt a ha').1 h⟩
    · rintro ⟨a, ha, h⟩
      exact ⟨f a, List.mem_map_of_mem ha, (pt a ha).2 h⟩

/-! ## The recursion in matrix-index form -/

theorem Wins_succ {n : ℕ} {L R : List ℕ} : Wins (n + 1) L R ↔ ∃ a ∈ L, ∀ b ∈ R, Legal a R b →
      if b < a then Wins n (L.erase a) (R.erase b) else ¬ Wins n (R.erase b) (L.erase a) :=
  Iff.rfl

variable {n : ℕ} {d : List Bool}

theorem trick (hd : d ∈ deals (n + 1)) {i j : ℤ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) (hj1 : 1 ≤ j)
    (hj2 : j ≤ n + 1) :
    (Wins n ((leaderHand d).erase (wCard d i)) ((followerHand d).erase (eCard d j)) ↔
      Wins n (leaderHand (sub d i j)) (followerHand (sub d i j))) ∧
    (Wins n ((followerHand d).erase (eCard d j)) ((leaderHand d).erase (wCard d i)) ↔
      Wins n (followerHand (sub d i j)) (leaderHand (sub d i j))) := by
  have ha := wCard_mem hd hi1 hi2
  have hb := eCard_mem hd hj1 hj2
  obtain ⟨_, hLq, hRq⟩ := del2_facts hd ha hb
  have hg := (good_of_mem_deals hd).1
  have hab : wCard d i ≠ eCard d j := hg.ne ha hb
  have rest : ∀ x, x ∈ (leaderHand d).erase (wCard d i) ∨
      x ∈ (followerHand d).erase (eCard d j) → x ≠ wCard d i ∧ x ≠ eCard d j := by
    rintro x (h | h)
    · have := (hg.nodupL.mem_erase_iff).1 h
      exact ⟨this.1, hg.ne this.2 hb⟩
    · have := (hg.nodupR.mem_erase_iff).1 h
      exact ⟨(hg.ne ha this.2).symm, this.1⟩
  unfold sub
  rw [hLq, hRq]
  exact ⟨(Wins_map (shift (wCard d i) (eCard d j)) (fun x hx y hy hxy =>
      shift_lt hab (rest x hx).1 (rest x hx).2 (rest y hy).1 (rest y hy).2 hxy)).symm,
    (Wins_map (shift (wCard d i) (eCard d j)) (fun x hx y hy hxy =>
      shift_lt hab (rest x hx.symm).1 (rest x hx.symm).2 (rest y hy.symm).1
        (rest y hy.symm).2 hxy)).symm⟩

theorem A_one_iff {N : ℕ} {d : List Bool} (hd : d ∈ deals N) {i j : ℤ} (hi1 : 1 ≤ i) (hi2 : i ≤ N)
    (hj1 : 1 ≤ j) (hj2 : j ≤ N) : A N d i j = 1 ↔ eCard d j < wCard d i := by
  have hne := wCard_ne_eCard hd hi1 hi2 hj1 hj2
  unfold A
  rw [ite_eq_left ⟨hi1, hi2, hj1, hj2⟩]
  split_ifs with h <;> simp [h] <;> omega

theorem A_neg_iff {N : ℕ} {d : List Bool} (hd : d ∈ deals N) {i j : ℤ} (hi1 : 1 ≤ i) (hi2 : i ≤ N)
    (hj1 : 1 ≤ j) (hj2 : j ≤ N) : A N d i j = -1 ↔ wCard d i < eCard d j := by
  have hne := wCard_ne_eCard hd hi1 hi2 hj1 hj2
  unfold A
  rw [ite_eq_left ⟨hi1, hi2, hj1, hj2⟩]
  split_ifs with h <;> simp [h] <;> omega

theorem mem_leader (hd : d ∈ deals (n + 1)) {a : ℕ} :
    a ∈ leaderHand d ↔ ∃ i : ℤ, 1 ≤ i ∧ i ≤ n + 1 ∧ a = wCard d i := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem h
    rw [length_leaderHand hd] at hi
    exact ⟨(i : ℤ) + 1, by omega, by omega, by simp [wCard]⟩
  · rintro ⟨i, hi1, hi2, rfl⟩
    exact wCard_mem hd hi1 hi2

theorem mem_follower (hd : d ∈ deals (n + 1)) {a : ℕ} :
    a ∈ followerHand d ↔ ∃ i : ℤ, 1 ≤ i ∧ i ≤ n + 1 ∧ a = eCard d i := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem h
    rw [length_followerHand hd] at hi
    exact ⟨(i : ℤ) + 1, by omega, by omega, by simp [eCard]⟩
  · rintro ⟨i, hi1, hi2, rfl⟩
    exact eCard_mem hd hi1 hi2

/-- The greedy rule in matrix form: if some East card beats `W_i`, East's reply must too. -/
def LegalM (n : ℕ) (d : List Bool) (i j : ℤ) : Prop :=
  (∃ q : ℤ, 1 ≤ q ∧ q ≤ n ∧ A n d i q = -1) → A n d i j = -1

theorem wins_succ_iff (hd : d ∈ deals (n + 1)) :
    Wins (n + 1) (leaderHand d) (followerHand d) ↔
      ∃ i : ℤ, 1 ≤ i ∧ i ≤ n + 1 ∧ ∀ j : ℤ, 1 ≤ j → j ≤ n + 1 → LegalM (n + 1) d i j →
        (if A (n + 1) d i j = 1 then Wins n (leaderHand (sub d i j)) (followerHand (sub d i j))
         else ¬ Wins n (followerHand (sub d i j)) (leaderHand (sub d i j))) := by
  rw [Wins_succ]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨i, hi1, hi2, rfl⟩ := (mem_leader hd).1 ha
    refine ⟨i, hi1, hi2, fun j hj1 hj2 hlm => ?_⟩
    have hb := eCard_mem hd hj1 hj2
    have hleg : Legal (wCard d i) (followerHand d) (eCard d j) := by
      intro ⟨c, hc, hac⟩
      obtain ⟨q, hq1, hq2, rfl⟩ := (mem_follower hd).1 hc
      have := hlm ⟨q, hq1, hq2, (A_neg_iff hd hi1 hi2 hq1 hq2).2 hac⟩
      exact (A_neg_iff hd hi1 hi2 hj1 hj2).1 this
    have := h _ hb hleg
    have t := trick hd hi1 hi2 hj1 hj2
    by_cases hw : A (n + 1) d i j = 1
    · rw [ite_eq_left hw]
      rw [ite_eq_left ((A_one_iff hd hi1 hi2 hj1 hj2).1 hw)] at this
      exact t.1.1 this
    · rw [ite_eq_right hw]
      have hw' : ¬ eCard d j < wCard d i := fun h' => hw ((A_one_iff hd hi1 hi2 hj1 hj2).2 h')
      rw [ite_eq_right hw'] at this
      exact fun h' => this (t.2.2 h')
  · rintro ⟨i, hi1, hi2, h⟩
    refine ⟨wCard d i, wCard_mem hd hi1 hi2, fun b hb hleg => ?_⟩
    obtain ⟨j, hj1, hj2, rfl⟩ := (mem_follower hd).1 hb
    have hlm : LegalM (n + 1) d i j := by
      intro ⟨q, hq1, hq2, hq⟩
      have := hleg ⟨eCard d q, eCard_mem hd hq1 hq2, (A_neg_iff hd hi1 hi2 hq1 hq2).1 hq⟩
      exact (A_neg_iff hd hi1 hi2 hj1 hj2).2 this
    have := h j hj1 hj2 hlm
    have t := trick hd hi1 hi2 hj1 hj2
    by_cases hw : A (n + 1) d i j = 1
    · rw [ite_eq_left hw] at this
      rw [ite_eq_left ((A_one_iff hd hi1 hi2 hj1 hj2).1 hw)]
      exact t.1.2 this
    · rw [ite_eq_right hw] at this
      have hw' : ¬ eCard d j < wCard d i := fun h' => hw ((A_one_iff hd hi1 hi2 hj1 hj2).2 h')
      rw [ite_eq_right hw']
      exact fun h' => this (t.2.1 h')


/-! ## Effect of one trick on the trace -/

theorem A_anti_col {N : ℕ} {d : List Bool} (hd : d ∈ deals N) {r c c' : ℤ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ N) (hc : 1 ≤ c) (hcc : c ≤ c') (hc' : c' ≤ N) : A N d r c' ≤ A N d r c := by
  rcases A_pm hd hr1 hr2 hc (by omega) with h | h
  · rw [h]; have := A_bounds N d r c'; omega
  · rcases A_pm hd hr1 hr2 (by omega) hc' with h' | h'
    · have := A_mono hd hr1 le_rfl hr2 hc hcc hc' h'; omega
    · omega

theorem A_mono_row {N : ℕ} {d : List Bool} (hd : d ∈ deals N) {r r' c : ℤ} (hr1 : 1 ≤ r)
    (hrr : r ≤ r') (hr2 : r' ≤ N) (hc1 : 1 ≤ c) (hc2 : c ≤ N) : A N d r c ≤ A N d r' c := by
  rcases A_pm hd hr1 (by omega) hc1 hc2 with h | h
  · have := A_mono hd hr1 hrr hr2 hc1 le_rfl hc2 h; omega
  · have := A_bounds N d r' c; omega

/-- `T_0` of the remaining deal, as the sum of the entries along the shifted diagonal. -/
theorem T0_sub {d d' : List Bool} {i j : ℤ} (hdel : IsDel n d d' i j) :
    T n d' 0 = sumFrom (fun p => A (n + 1) d (P82.sg i p) (P82.sg j p)) 1 n := by
  unfold T isum
  rw [show ((n : ℤ) + 1 - 1).toNat = n by omega]
  apply Whist.sumFrom_congr
  intro p hp1 hp2
  have := hdel.entry p p (by omega) (by omega) (by omega) (by omega)
  simp only [add_zero]
  rw [this]
  rfl

theorem T0_full {d : List Bool} :
    T (n + 1) d 0 = sumFrom (fun p => A (n + 1) d p p) 1 (n + 1) := by
  unfold T isum
  rw [show (((n + 1 : ℕ) : ℤ) + 1 - 1).toNat = n + 1 by omega]
  apply Whist.sumFrom_congr
  intro p hp1 hp2
  simp

theorem T0_diff {d d' : List Bool} {i j : ℤ} (hdel : IsDel n d d' i j) :
    T n d' 0 = (T (n + 1) d 0 - A (n + 1) d i i) +
      sumFrom (fun p => A (n + 1) d (P82.sg i p) (P82.sg j p) -
        A (n + 1) d (P82.sg i p) (P82.sg i p)) 1 n := by
  have h1 := P82.sumFrom_del (fun p => A (n + 1) d p p) (n := n) hdel.i1 hdel.i2
  have h2 := P82.sumFrom_add_fun (fun p => A (n + 1) d (P82.sg i p) (P82.sg j p) -
        A (n + 1) d (P82.sg i p) (P82.sg i p)) (fun p => A (n + 1) d (P82.sg i p) (P82.sg i p)) 1 n
  rw [T0_sub hdel, T0_full]
  simp only [P82.sg] at h1 h2 ⊢
  have e : sumFrom (fun p => A (n + 1) d (if p < i then p else p + 1) (if p < j then p else p + 1)) 1 n
      = sumFrom (fun p => (A (n + 1) d (if p < i then p else p + 1) (if p < j then p else p + 1) -
        A (n + 1) d (if p < i then p else p + 1) (if p < i then p else p + 1)) +
        A (n + 1) d (if p < i then p else p + 1) (if p < i then p else p + 1)) 1 n := by
    apply Whist.sumFrom_congr; intro p _ _; ring
  rw [e, h2, h1]
  ring

theorem sg_bounds {i : ℤ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) {p : ℤ} (hp1 : 1 ≤ p) (hp2 : p ≤ n) :
    1 ≤ P82.sg i p ∧ P82.sg i p ≤ (n : ℤ) + 1 := by
  unfold P82.sg; split_ifs <;> omega

/-- Row `i` against column `j ≥ i`: deleting cards can only help West. -/
theorem T0_ge_of_le {d d' : List Bool} {i j : ℤ} (hdel : IsDel n d d' i j) (hij : i ≤ j) :
    T (n + 1) d 0 - A (n + 1) d i i ≤ T n d' 0 := by
  rw [T0_diff hdel]
  have : 0 ≤ sumFrom (fun p => A (n + 1) d (P82.sg i p) (P82.sg j p) -
        A (n + 1) d (P82.sg i p) (P82.sg i p)) 1 n := by
    have := P82.sumFrom_mono (f := fun _ => (0 : ℤ)) (g := fun p => A (n + 1) d (P82.sg i p) (P82.sg j p) -
        A (n + 1) d (P82.sg i p) (P82.sg i p)) (lo := 1) (c := n) (fun p hp1 hp2 => by
      have hb := sg_bounds hdel.i1 hdel.i2 (p := p) hp1 (by omega)
      have hc : P82.sg j p ≤ P82.sg i p := by unfold P82.sg; split_ifs <;> omega
      have hb2 := sg_bounds hdel.j1 hdel.j2 (p := p) hp1 (by omega)
      have := A_anti_col hdel.mem (r := P82.sg i p) hb.1 hb.2 hb2.1 hc (by
        have := sg_bounds hdel.i1 hdel.i2 (p := p) hp1 (by omega); exact_mod_cast this.2)
      omega)
    rw [P82.sumFrom_const] at this
    simpa using this
  omega

theorem T0_le_of_ge {d d' : List Bool} {i j : ℤ} (hdel : IsDel n d d' i j) (hji : j ≤ i) :
    T n d' 0 ≤ T (n + 1) d 0 - A (n + 1) d i i := by
  rw [T0_diff hdel]
  have : sumFrom (fun p => A (n + 1) d (P82.sg i p) (P82.sg j p) -
        A (n + 1) d (P82.sg i p) (P82.sg i p)) 1 n ≤ 0 := by
    have := P82.sumFrom_mono (g := fun _ => (0 : ℤ)) (f := fun p => A (n + 1) d (P82.sg i p) (P82.sg j p) -
        A (n + 1) d (P82.sg i p) (P82.sg i p)) (lo := 1) (c := n) (fun p hp1 hp2 => by
      have hb := sg_bounds hdel.i1 hdel.i2 (p := p) hp1 (by omega)
      have hc : P82.sg i p ≤ P82.sg j p := by unfold P82.sg; split_ifs <;> omega
      have hb2 := sg_bounds hdel.j1 hdel.j2 (p := p) hp1 (by omega)
      have := A_anti_col hdel.mem (r := P82.sg i p) hb.1 hb.2 hb.1 hc (by
        have := sg_bounds hdel.j1 hdel.j2 (p := p) hp1 (by omega); exact_mod_cast this.2)
      omega)
    rw [P82.sumFrom_const] at this
    simpa using this
  omega


theorem T0_ge_of_lt {d d' : List Bool} {i j : ℤ} (hdel : IsDel n d d' i j) (hji : j ≤ i)
    (hyp : ∀ p : ℤ, j ≤ p → p < i → A (n + 1) d p (p + 1) = A (n + 1) d p p) :
    T (n + 1) d 0 - A (n + 1) d i i ≤ T n d' 0 := by
  rw [T0_diff hdel]
  have : 0 ≤ sumFrom (fun p => A (n + 1) d (P82.sg i p) (P82.sg j p) -
        A (n + 1) d (P82.sg i p) (P82.sg i p)) 1 n := by
    have := P82.sumFrom_mono (f := fun _ => (0 : ℤ)) (g := fun p => A (n + 1) d (P82.sg i p) (P82.sg j p) -
        A (n + 1) d (P82.sg i p) (P82.sg i p)) (lo := 1) (c := n) (fun p hp1 hp2 => by
      by_cases hp : j ≤ p ∧ p < i
      · have e1 : P82.sg i p = p := by unfold P82.sg; split_ifs <;> omega
        have e2 : P82.sg j p = p + 1 := by unfold P82.sg; split_ifs <;> omega
        rw [e1, e2, hyp p hp.1 hp.2]; simp
      · have e : P82.sg j p = P82.sg i p := by unfold P82.sg; split_ifs <;> omega
        rw [e]; simp)
    rw [P82.sumFrom_const] at this
    simpa using this
  omega

theorem ind_nonpos (c : ℤ) : ∀ (lo : ℤ) (cnt : ℕ), c < lo →
    sumFrom (fun p => if p = c then (2 : ℤ) else 0) lo cnt = 0 := by
  intro lo cnt h
  exact Whist.sumFrom_eq_zero (fun p hp _ => by rw [ite_eq_right (by omega)])

theorem ind_le (c : ℤ) : ∀ (cnt : ℕ) (lo : ℤ),
    sumFrom (fun p => if p = c then (2 : ℤ) else 0) lo cnt ≤ 2
  | 0, lo => by simp [sumFrom]
  | cnt + 1, lo => by
    simp only [sumFrom]
    by_cases h : lo = c
    · rw [ite_eq_left h, ind_nonpos c (lo + 1) cnt (by omega)]; omega
    · rw [ite_eq_right h]; have := ind_le c cnt (lo + 1); omega

theorem T0_le_of_lt {d d' : List Bool} {i j : ℤ} (hdel : IsDel n d d' i j) (hij : i < j)
    (hyp : ∀ q : ℤ, 1 ≤ q → q < j → A (n + 1) d i q = 1) :
    T n d' 0 ≤ T (n + 1) d 0 - A (n + 1) d i i + 2 := by
  rw [T0_diff hdel]
  have : sumFrom (fun p => A (n + 1) d (P82.sg i p) (P82.sg j p) -
        A (n + 1) d (P82.sg i p) (P82.sg i p)) 1 n ≤ 2 := by
    have h1 := P82.sumFrom_mono (g := fun p => if p = j - 1 then (2 : ℤ) else 0)
      (f := fun p => A (n + 1) d (P82.sg i p) (P82.sg j p) -
        A (n + 1) d (P82.sg i p) (P82.sg i p)) (lo := 1) (c := n) (fun p hp1 hp2 => by
      have hb := sg_bounds hdel.i1 hdel.i2 (p := p) hp1 (by omega)
      have hb2 := sg_bounds hdel.j1 hdel.j2 (p := p) hp1 (by omega)
      have bd1 := A_bounds (n + 1) d (P82.sg i p) (P82.sg j p)
      have bd2 := A_bounds (n + 1) d (P82.sg i p) (P82.sg i p)
      by_cases hp : i ≤ p ∧ p < j
      · have e1 : P82.sg i p = p + 1 := by unfold P82.sg; split_ifs <;> omega
        have e2 : P82.sg j p = p := by unfold P82.sg; split_ifs <;> omega
        by_cases hpj : p = j - 1
        · rw [ite_eq_left hpj]; omega
        · rw [ite_eq_right hpj]
          have a1 := hyp (p + 1) (by omega) (by omega)
          have a2 := A_mono_row hdel.mem (r := i) (r' := p + 1) (c := p + 1) hdel.i1
            (by omega) (by omega) (by omega) (by omega)
          rw [e1, e2]
          have a3 := A_bounds (n + 1) d (p + 1) p
          omega
      · have e : P82.sg j p = P82.sg i p := by unfold P82.sg; split_ifs <;> omega
        rw [e]
        by_cases hpj : p = j - 1 <;> simp [hpj])
    have h2 := ind_le (j - 1) n 1
    omega
  omega


/-! ## The induction -/

theorem T0_zero (d : List Bool) : T 0 d 0 = 0 := by simp [T, isum, sumFrom]

theorem T0_map_not (hd : d ∈ deals n) : T n (d.map not) 0 = -T n d 0 := by
  unfold T isum
  have e := P82.sumFrom_mul_fun (-1) (fun p => A n d p (p + 0)) 1 ((n : ℤ) + 1 - 1).toNat
  have e2 : sumFrom (fun p => A n (d.map not) p (p + 0)) 1 ((n : ℤ) + 1 - 1).toNat =
      sumFrom (fun p => -1 * A n d p (p + 0)) 1 ((n : ℤ) + 1 - 1).toNat := by
    apply Whist.sumFrom_congr
    intro p _ _
    rw [A_map_not hd]; simp
  rw [e2, e]; ring

theorem east_of (hd : d ∈ deals n)
    (ih : ∀ d ∈ deals n, (Wins n (leaderHand d) (followerHand d) ↔ 0 ≤ T n d 0)) :
    Wins n (followerHand d) (leaderHand d) ↔ T n d 0 ≤ 0 := by
  have := ih _ (map_not_mem_deals hd)
  rw [leaderHand_map_not, followerHand_map_not, T0_map_not hd] at this
  rw [this]; omega

theorem west_lead : ∀ n : ℕ, ∀ d ∈ deals n,
    (Wins n (leaderHand d) (followerHand d) ↔ 0 ≤ T n d 0)
  | 0 => by intro d hd; simp [Wins, T0_zero]
  | n + 1 => by
    intro d hd
    have ih := west_lead n
    rw [wins_succ_iff hd]
    have hprof := P82.exists_prof hd
    obtain ⟨C, hC⟩ := hprof
    -- payoff of a first trick, as a statement about `T_0` of the remaining deal
    have pay1 : ∀ i j : ℤ, 1 ≤ i → i ≤ n + 1 → 1 ≤ j → j ≤ n + 1 →
        A (n + 1) d i j = 1 → (Wins n (leaderHand (sub d i j)) (followerHand (sub d i j)) ↔
          0 ≤ T n (sub d i j) 0) := fun i j hi1 hi2 hj1 hj2 _ =>
      ih _ (isDel_sub hd hi1 hi2 hj1 hj2).mem'
    have pay2 : ∀ i j : ℤ, 1 ≤ i → i ≤ n + 1 → 1 ≤ j → j ≤ n + 1 →
        (¬ Wins n (followerHand (sub d i j)) (leaderHand (sub d i j)) ↔ 0 < T n (sub d i j) 0) :=
      fun i j hi1 hi2 hj1 hj2 => by
        rw [east_of (isDel_sub hd hi1 hi2 hj1 hj2).mem' ih]; omega
    constructor
    · -- the player on lead cannot win if `T_0 < 0`
      rintro ⟨i, hi1, hi2, h⟩
      by_contra hneg
      push Not at hneg
      by_cases hrow : ∃ q : ℤ, 1 ≤ q ∧ q ≤ n + 1 ∧ A (n + 1) d i q = -1
      · obtain ⟨q0, hq01, hq02, hq0⟩ := hrow
        obtain ⟨c0, c1, c2⟩ := hC i hi1 hi2
        have hc : ∀ q : ℤ, 1 ≤ q → q ≤ n + 1 → (A (n + 1) d i q = 1 ↔ q ≤ C i) := c2
        have hq0c : C i < q0 := by
          by_contra hh
          have := (hc q0 hq01 hq02).2 (by omega); omega
        have hj1 : 1 ≤ C i + 1 := by omega
        have hj2 : C i + 1 ≤ (n : ℤ) + 1 := by omega
        have hAj : A (n + 1) d i (C i + 1) = -1 := by
          rcases A_pm hd hi1 hi2 hj1 hj2 with h' | h'
          · have := (hc _ hj1 hj2).1 h'; omega
          · exact h'
        have hdel := isDel_sub hd hi1 hi2 hj1 hj2
        have hh := h (C i + 1) hj1 hj2 (fun _ => hAj)
        rw [ite_eq_right (by omega)] at hh
        have hpos := (pay2 i (C i + 1) hi1 hi2 hj1 hj2).1 hh
        by_cases hji : C i + 1 ≤ i
        · have h1 := T0_le_of_ge hdel hji
          have h2 := A_anti_col hd (r := i) hi1 hi2 hj1 hji hi2
          have h3 := A_bounds (n + 1) d i i
          omega
        · have h1 := T0_le_of_lt hdel (by omega) (fun q hq1 hq2 => (hc q hq1 (by omega)).2 (by omega))
          have h2 : A (n + 1) d i i = 1 := (hc i hi1 hi2).2 (by omega)
          omega
      · have hone : A (n + 1) d i 1 = 1 := by
          rcases A_pm hd hi1 hi2 le_rfl (by omega : (1 : ℤ) ≤ n + 1) with h' | h'
          · exact h'
          · exact absurd ⟨1, le_rfl, by omega, h'⟩ hrow
        have hii : A (n + 1) d i i = 1 := by
          rcases A_pm hd hi1 hi2 hi1 hi2 with h' | h'
          · exact h'
          · exact absurd ⟨i, hi1, hi2, h'⟩ hrow
        have hdel := isDel_sub hd hi1 hi2 (le_refl 1) (by omega : (1 : ℤ) ≤ n + 1)
        have hh := h 1 le_rfl (by omega) (fun hq => absurd hq hrow)
        rw [ite_eq_left hone] at hh
        have := (pay1 i 1 hi1 hi2 le_rfl (by omega) hone).1 hh
        have h1 := T0_le_of_ge hdel hi1
        omega
    · intro hT
      by_cases hdiag : ∃ p : ℤ, 1 ≤ p ∧ p ≤ n + 1 ∧ A (n + 1) d p p = -1
      · obtain ⟨i, hi1, hi2, hii⟩ := hdiag
        refine ⟨i, hi1, hi2, fun j hj1 hj2 hlm => ?_⟩
        have hAj : A (n + 1) d i j = -1 := hlm ⟨i, hi1, hi2, hii⟩
        rw [ite_eq_right (by omega)]
        rw [pay2 i j hi1 hi2 hj1 hj2]
        have hdel := isDel_sub hd hi1 hi2 hj1 hj2
        by_cases hij : i ≤ j
        · have := T0_ge_of_le hdel hij
          omega
        · have hyp : ∀ p : ℤ, j ≤ p → p < i → A (n + 1) d p (p + 1) = A (n + 1) d p p := by
            intro p hjp hpi
            have a1 := A_anti_col hd (r := i) hi1 hi2 hj1 hjp (by omega : p ≤ n + 1)
            have a2 := A_mono_row hd (r := p) (r' := i) (c := p) (by omega) (by omega) hi2
              (by omega) (by omega)
            have a3 := A_anti_col hd (r := p) (by omega) (by omega) (by omega)
              (by omega : p ≤ p + 1) (by omega : p + 1 ≤ n + 1)
            have b1 := A_bounds (n + 1) d p p
            have b2 := A_bounds (n + 1) d p (p + 1)
            omega
          have := T0_ge_of_lt hdel (by omega) hyp
          omega
      · push Not at hdiag
        have hd1 : ∀ p : ℤ, 1 ≤ p → p ≤ n + 1 → A (n + 1) d p p = 1 := by
          intro p hp1 hp2
          rcases A_pm hd hp1 hp2 hp1 hp2 with h' | h'
          · exact h'
          · exact absurd h' (hdiag p hp1 hp2)
        have hTN : T (n + 1) d 0 = (n : ℤ) + 1 := by
          rw [T0_full, Whist.sumFrom_congr (g := fun _ => (1 : ℤ))
            (fun p hp1 hp2 => hd1 p hp1 (by push_cast at hp2; omega)), P82.sumFrom_const]
          push_cast; omega
        refine ⟨1, le_rfl, by omega, fun j hj1 hj2 _ => ?_⟩
        have hdel := isDel_sub hd (le_refl 1) (by omega : (1 : ℤ) ≤ n + 1) hj1 hj2
        have h1 := T0_ge_of_le hdel hj1
        have h11 := hd1 1 le_rfl (by omega)
        by_cases hAj : A (n + 1) d 1 j = 1
        · rw [ite_eq_left hAj]
          rw [pay1 1 j le_rfl (by omega) hj1 hj2 hAj]
          omega
        · rw [ite_eq_right hAj]
          rw [pay2 1 j le_rfl (by omega) hj1 hj2]
          have hj : j ≠ 1 := by
            rintro rfl; exact hAj h11
          omega


/-! ## Theorem 7.2 -/

theorem sumFrom_eq_sum_range (f : ℤ → ℤ) : ∀ (c : ℕ) (lo : ℤ),
    sumFrom f lo c = ∑ k ∈ Finset.range c, f (lo + k)
  | 0, lo => by simp [sumFrom]
  | c + 1, lo => by
    rw [Finset.sum_range_succ', sumFrom, sumFrom_eq_sum_range f c (lo + 1)]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    congr 1; ring

/-- `tr(A) = Σ_{i=1}^n A_{ii}`. -/
def trace (n : ℕ) (d : List Bool) : ℤ := ∑ i : Fin n, A n d ((i : ℕ) + 1) ((i : ℕ) + 1)

theorem trace_eq_T (n : ℕ) (d : List Bool) : trace n d = T n d 0 := by
  unfold trace T isum
  rw [sumFrom_eq_sum_range, show ((n : ℤ) + 1 - 1).toNat = n by omega,
    Fin.sum_univ_eq_sum_range (fun k => A n d ((k : ℤ) + 1) ((k : ℤ) + 1)) n]
  apply Finset.sum_congr rfl
  intro k _
  simp [add_comm]


/-- West wins Five-card on the deal `d`, with West on lead (`true`) or East on lead (`false`).
West's hand is `leaderHand d`, East's is `followerHand d`. "East wins" is the negation (the game
is determined: `¬ Wins` is, unfolded, the existence of a winning strategy for the follower). -/
def westWins (n : ℕ) (d : List Bool) : Bool → Prop
  | true => Wins n (leaderHand d) (followerHand d)
  | false => ¬ Wins n (followerHand d) (leaderHand d)

/-- The player on lead wins iff his side of `tr(A)` is non-strict: West on lead wins iff
`0 ≤ tr(A)`, East on lead wins iff `tr(A) ≤ 0`. (Theorem 7.2 in one line.) -/
theorem five_card (hd : d ∈ deals n) :
    (Wins n (leaderHand d) (followerHand d) ↔ 0 ≤ trace n d) ∧
    (Wins n (followerHand d) (leaderHand d) ↔ trace n d ≤ 0) := by
  rw [trace_eq_T]
  exact ⟨west_lead n d hd, east_of hd (west_lead n)⟩

/-- **Theorem 7.2** (p. 12). *If `tr(A) > 0`, then West has a winning strategy at Five-card. If
`tr(A) < 0`, then East has a winning strategy. Finally, if `tr(A) = 0`, then the player on lead
has a winning strategy.* Here "West wins whoever leads" is `westWins n d true ∧ westWins n d false`
and so on; this holds for every `n` and every deal `d` of `1..2n`. -/
theorem theorem_7_2 (hd : d ∈ deals n) :
    (0 < trace n d → westWins n d true ∧ westWins n d false) ∧
    (trace n d < 0 → ¬ westWins n d true ∧ ¬ westWins n d false) ∧
    (trace n d = 0 → westWins n d true ∧ ¬ westWins n d false) := by
  obtain ⟨h1, h2⟩ := five_card hd
  simp only [westWins]
  refine ⟨fun h => ⟨h1.2 (by omega), fun h' => by have := h2.1 h'; omega⟩,
    fun h => ⟨fun h' => by have := h1.1 h'; omega, fun h' => h' (h2.2 (by omega))⟩,
    fun h => ⟨h1.2 (by omega), fun h' => h' (h2.2 (by omega))⟩⟩

/-! # Theorem 7.1: the normal strategy in Generalized Greedy Whist

Games here are played on the matrix `A` (moves are indices `i`, `j` of `W_i`, `E_j`; the
remaining deal is `sub d i j`). An *outcome* is the set of tricks West wins, relative to the
game it is played in; after one trick it is `insert 1 (shiftOut y)` (West won) or `shiftOut y`
(East won), where `y` is the outcome of the remaining game. -/

/-- Outcome of a game, seen from one trick later. -/
def shiftOut (y : Finset ℕ) : Finset ℕ := y.image (· + 1)

/-- The elements of `x` in decreasing order. -/
def descList (x : Finset ℕ) : List ℕ := ((List.range (x.sup id + 1)).filter (· ∈ x)).reverse

/-- The order of the lattice `L_n` (p. 10): `x ≤ y` iff `|x| ≤ |y|` and the `|x|` largest
elements of `y` dominate the elements of `x` (largest against largest, and so on). -/
def LnLE (x y : Finset ℕ) : Prop :=
  x.card ≤ y.card ∧ List.Forall₂ (· ≤ ·) (descList x) ((descList y).take x.card)

/-- Normal lead for West (p. 6): if all West's cards are high, anything; otherwise `W_i` for
some `A_{ij} = -1` with `j - i` as small as possible. -/
def NormLeadW (N : ℕ) (d : List Bool) (i : ℤ) : Prop :=
  (∀ p q : ℤ, 1 ≤ p → p ≤ N → 1 ≤ q → q ≤ N → A N d p q = 1) ∨
  ∃ j : ℤ, 1 ≤ j ∧ j ≤ N ∧ A N d i j = -1 ∧
    ∀ p q : ℤ, 1 ≤ p → p ≤ N → 1 ≤ q → q ≤ N → A N d p q = -1 → j - i ≤ q - p

/-- Normal lead for East: all East's cards high: anything; otherwise `E_j` for some `A_{ij} = 1`
with `i - j` as small as possible. -/
def NormLeadE (N : ℕ) (d : List Bool) (j : ℤ) : Prop :=
  (∀ p q : ℤ, 1 ≤ p → p ≤ N → 1 ≤ q → q ≤ N → A N d p q = -1) ∨
  ∃ i : ℤ, 1 ≤ i ∧ i ≤ N ∧ A N d i j = 1 ∧
    ∀ p q : ℤ, 1 ≤ p → p ≤ N → 1 ≤ q → q ≤ N → A N d p q = 1 → i - j ≤ p - q

/-- Normal reply for East to the lead `W_i` (p. 5, with the greedy rule): the smallest card
that takes the trick, if East can take it; otherwise the smallest card. -/
def NormReplyE (N : ℕ) (d : List Bool) (i j : ℤ) : Prop :=
  ((∃ q : ℤ, 1 ≤ q ∧ q ≤ N ∧ A N d i q = -1) →
    A N d i j = -1 ∧ ∀ q : ℤ, 1 ≤ q → q ≤ N → A N d i q = -1 → j ≤ q) ∧
  ((∀ q : ℤ, 1 ≤ q → q ≤ N → A N d i q = 1) → j = 1)

/-- Normal reply for West to the lead `E_j`. -/
def NormReplyW (N : ℕ) (d : List Bool) (i j : ℤ) : Prop :=
  ((∃ p : ℤ, 1 ≤ p ∧ p ≤ N ∧ A N d p j = 1) →
    A N d i j = 1 ∧ ∀ p : ℤ, 1 ≤ p → p ≤ N → A N d p j = 1 → i ≤ p) ∧
  ((∀ p : ℤ, 1 ≤ p → p ≤ N → A N d p j = -1) → i = 1)

/-- The greedy rule for West as second player. -/
def LegalW (N : ℕ) (d : List Bool) (i j : ℤ) : Prop :=
  (∃ p : ℤ, 1 ≤ p ∧ p ≤ N ∧ A N d p j = 1) → A N d i j = 1

/-- `Force nW nE N d lead P`: West has a strategy (the normal one if `nW`) forcing the outcome
into `P` against every East play (only the normal one if `nE`), in Greedy Whist on the deal `d`
with `N` tricks to play, West on lead iff `lead`. -/
def Force (nW nE : Bool) : ℕ → List Bool → Bool → (Finset ℕ → Prop) → Prop
  | 0, _, _, P => P ∅
  | n + 1, d, true, P =>
    ∃ i : ℤ, 1 ≤ i ∧ i ≤ n + 1 ∧ (nW = true → NormLeadW (n + 1) d i) ∧
      ∀ j : ℤ, 1 ≤ j → j ≤ n + 1 → LegalM (n + 1) d i j → (nE = true → NormReplyE (n + 1) d i j) →
        (if A (n + 1) d i j = 1
          then Force nW nE n (sub d i j) true (fun y => P (insert 1 (shiftOut y)))
          else Force nW nE n (sub d i j) false (fun y => P (shiftOut y)))
  | n + 1, d, false, P =>
    ∀ j : ℤ, 1 ≤ j → j ≤ n + 1 → (nE = true → NormLeadE (n + 1) d j) →
      ∃ i : ℤ, 1 ≤ i ∧ i ≤ n + 1 ∧ LegalW (n + 1) d i j ∧ (nW = true → NormReplyW (n + 1) d i j) ∧
        (if A (n + 1) d i j = 1
          then Force nW nE n (sub d i j) true (fun y => P (insert 1 (shiftOut y)))
          else Force nW nE n (sub d i j) false (fun y => P (shiftOut y)))

/-- `Reach nW nE N d lead y`: `y` is the outcome of some play in which West follows the normal
strategy if `nW` and East if `nE` (both obeying the greedy rule). -/
def Reach (nW nE : Bool) : ℕ → List Bool → Bool → Finset ℕ → Prop
  | 0, _, _, y => y = ∅
  | n + 1, d, true, y =>
    ∃ i j : ℤ, 1 ≤ i ∧ i ≤ n + 1 ∧ 1 ≤ j ∧ j ≤ n + 1 ∧ (nW = true → NormLeadW (n + 1) d i) ∧
      LegalM (n + 1) d i j ∧ (nE = true → NormReplyE (n + 1) d i j) ∧
        (if A (n + 1) d i j = 1
          then ∃ y', Reach nW nE n (sub d i j) true y' ∧ y = insert 1 (shiftOut y')
          else ∃ y', Reach nW nE n (sub d i j) false y' ∧ y = shiftOut y')
  | n + 1, d, false, y =>
    ∃ i j : ℤ, 1 ≤ i ∧ i ≤ n + 1 ∧ 1 ≤ j ∧ j ≤ n + 1 ∧ (nE = true → NormLeadE (n + 1) d j) ∧
      LegalW (n + 1) d i j ∧ (nW = true → NormReplyW (n + 1) d i j) ∧
        (if A (n + 1) d i j = 1
          then ∃ y', Reach nW nE n (sub d i j) true y' ∧ y = insert 1 (shiftOut y')
          else ∃ y', Reach nW nE n (sub d i j) false y' ∧ y = shiftOut y')


/-! ### Existence of normal moves -/

theorem exists_min_int (p : ℤ → Prop) (lo : ℤ) (hlo : ∀ z, p z → lo ≤ z) (h : ∃ z, p z) :
    ∃ z, p z ∧ ∀ z', p z' → z ≤ z' := by
  classical
  have hex : ∃ k : ℕ, p (lo + k) := by
    obtain ⟨z, hz⟩ := h
    exact ⟨(z - lo).toNat, by have := hlo z hz; rw [show lo + ((z - lo).toNat : ℤ) = z by omega]; exact hz⟩
  refine ⟨lo + (Nat.find hex : ℤ), Nat.find_spec hex, fun z' hz' => ?_⟩
  have := Nat.find_min' hex (m := (z' - lo).toNat) (by
    have := hlo z' hz'; rw [show lo + ((z' - lo).toNat : ℤ) = z' by omega]; exact hz')
  have := hlo z' hz'
  omega

variable {N : ℕ}

theorem ex_NormLeadW (hd : d ∈ deals N) (hN : 1 ≤ N) :
    ∃ i : ℤ, 1 ≤ i ∧ i ≤ N ∧ NormLeadW N d i := by
  by_cases hall : ∀ p q : ℤ, 1 ≤ p → p ≤ N → 1 ≤ q → q ≤ N → A N d p q = 1
  · exact ⟨1, le_rfl, by omega, Or.inl hall⟩
  · push Not at hall
    obtain ⟨p0, q0, hp1, hp2, hq1, hq2, hne⟩ := hall
    have hneg : A N d p0 q0 = -1 := by
      rcases A_pm hd hp1 hp2 hq1 hq2 with h | h
      · exact absurd h hne
      · exact h
    obtain ⟨k, ⟨p, q, hp1', hp2', hq1', hq2', hpq, rfl⟩, hmin⟩ := exists_min_int
      (fun k => ∃ p q : ℤ, 1 ≤ p ∧ p ≤ N ∧ 1 ≤ q ∧ q ≤ N ∧ A N d p q = -1 ∧ q - p = k) (1 - N)
      (fun z ⟨p, q, h1, h2, h3, h4, _, hz⟩ => by omega) ⟨q0 - p0, p0, q0, hp1, hp2, hq1, hq2, hneg, rfl⟩
    exact ⟨p, hp1', hp2', Or.inr ⟨q, hq1', hq2', hpq, fun p' q' h1 h2 h3 h4 h5 =>
      hmin _ ⟨p', q', h1, h2, h3, h4, h5, rfl⟩⟩⟩

theorem ex_NormLeadE (hd : d ∈ deals N) (hN : 1 ≤ N) :
    ∃ j : ℤ, 1 ≤ j ∧ j ≤ N ∧ NormLeadE N d j := by
  by_cases hall : ∀ p q : ℤ, 1 ≤ p → p ≤ N → 1 ≤ q → q ≤ N → A N d p q = -1
  · exact ⟨1, le_rfl, by omega, Or.inl hall⟩
  · push Not at hall
    obtain ⟨p0, q0, hp1, hp2, hq1, hq2, hne⟩ := hall
    have hpos : A N d p0 q0 = 1 := by
      rcases A_pm hd hp1 hp2 hq1 hq2 with h | h
      · exact h
      · exact absurd h hne
    obtain ⟨k, ⟨p, q, hp1', hp2', hq1', hq2', hpq, rfl⟩, hmin⟩ := exists_min_int
      (fun k => ∃ p q : ℤ, 1 ≤ p ∧ p ≤ N ∧ 1 ≤ q ∧ q ≤ N ∧ A N d p q = 1 ∧ p - q = k) (1 - N)
      (fun z ⟨p, q, h1, h2, h3, h4, _, hz⟩ => by omega) ⟨p0 - q0, p0, q0, hp1, hp2, hq1, hq2, hpos, rfl⟩
    exact ⟨q, hq1', hq2', Or.inr ⟨p, hp1', hp2', hpq, fun p' q' h1 h2 h3 h4 h5 =>
      hmin _ ⟨p', q', h1, h2, h3, h4, h5, rfl⟩⟩⟩

theorem ex_NormReplyE (hd : d ∈ deals N) {i : ℤ} (hi1 : 1 ≤ i) (hi2 : i ≤ N) :
    ∃ j : ℤ, 1 ≤ j ∧ j ≤ N ∧ NormReplyE N d i j ∧ LegalM N d i j := by
  have hN : 1 ≤ N := by omega
  by_cases hrow : ∃ q : ℤ, 1 ≤ q ∧ q ≤ N ∧ A N d i q = -1
  · obtain ⟨j, hj, hmin⟩ := exists_min_int (fun q => 1 ≤ q ∧ q ≤ N ∧ A N d i q = -1) 1
      (fun z hz => hz.1) hrow
    refine ⟨j, hj.1, hj.2.1, ⟨fun _ => ⟨hj.2.2, fun q h1 h2 h3 => hmin q ⟨h1, h2, h3⟩⟩,
      fun hall => ?_⟩, fun _ => hj.2.2⟩
    obtain ⟨q, hq1, hq2, hq⟩ := hrow
    have := hall q hq1 hq2; omega
  · refine ⟨1, le_rfl, by omega, ⟨fun h => absurd h hrow, fun _ => rfl⟩, fun h => absurd h hrow⟩

theorem ex_NormReplyW (hd : d ∈ deals N) {j : ℤ} (hj1 : 1 ≤ j) (hj2 : j ≤ N) :
    ∃ i : ℤ, 1 ≤ i ∧ i ≤ N ∧ NormReplyW N d i j ∧ LegalW N d i j := by
  have hN : 1 ≤ N := by omega
  by_cases hcol : ∃ p : ℤ, 1 ≤ p ∧ p ≤ N ∧ A N d p j = 1
  · obtain ⟨i, hi, hmin⟩ := exists_min_int (fun p => 1 ≤ p ∧ p ≤ N ∧ A N d p j = 1) 1
      (fun z hz => hz.1) hcol
    refine ⟨i, hi.1, hi.2.1, ⟨fun _ => ⟨hi.2.2, fun p h1 h2 h3 => hmin p ⟨h1, h2, h3⟩⟩,
      fun hall => ?_⟩, fun _ => hi.2.2⟩
    obtain ⟨p, hp1, hp2, hp⟩ := hcol
    have := hall p hp1 hp2; omega
  · refine ⟨1, le_rfl, by omega, ⟨fun h => absurd h hcol, fun _ => rfl⟩, fun h => absurd h hcol⟩


/-! ### Basic facts about `Force` and `Reach` -/

theorem Force_W_mono : ∀ (N : ℕ) (d : List Bool) (lead : Bool) (P : Finset ℕ → Prop),
    Force true false N d lead P → Force false false N d lead P
  | 0, _, _, _, h => h
  | n + 1, d, true, P, h => by
    rw [Force.eq_2] at h ⊢
    obtain ⟨i, hi1, hi2, -, h⟩ := h
    refine ⟨i, hi1, hi2, fun h => absurd h (by simp), fun j hj1 hj2 hl hn => ?_⟩
    have := h j hj1 hj2 hl hn
    split_ifs at this ⊢
    · exact Force_W_mono n _ _ _ this
    · exact Force_W_mono n _ _ _ this
  | n + 1, d, false, P, h => by
    rw [Force.eq_3] at h ⊢
    intro j hj1 hj2 hn
    obtain ⟨i, hi1, hi2, hl, -, h⟩ := h j hj1 hj2 hn
    refine ⟨i, hi1, hi2, hl, fun h => absurd h (by simp), ?_⟩
    split_ifs at h ⊢
    · exact Force_W_mono n _ _ _ h
    · exact Force_W_mono n _ _ _ h

theorem Force_E_mono : ∀ (N : ℕ) (d : List Bool) (lead : Bool) (P : Finset ℕ → Prop),
    Force false false N d lead P → Force false true N d lead P
  | 0, _, _, _, h => h
  | n + 1, d, true, P, h => by
    rw [Force.eq_2] at h ⊢
    obtain ⟨i, hi1, hi2, hw, h⟩ := h
    refine ⟨i, hi1, hi2, hw, fun j hj1 hj2 hl _ => ?_⟩
    have := h j hj1 hj2 hl (fun h => absurd h (by simp))
    split_ifs at this ⊢
    · exact Force_E_mono n _ _ _ this
    · exact Force_E_mono n _ _ _ this
  | n + 1, d, false, P, h => by
    rw [Force.eq_3] at h ⊢
    intro j hj1 hj2 _
    obtain ⟨i, hi1, hi2, hl, hw, h⟩ := h j hj1 hj2 (fun h => absurd h (by simp))
    refine ⟨i, hi1, hi2, hl, hw, ?_⟩
    split_ifs at h ⊢
    · exact Force_E_mono n _ _ _ h
    · exact Force_E_mono n _ _ _ h

theorem Reach_subset : ∀ (nW nE : Bool) (N : ℕ) (d : List Bool) (lead : Bool) (y : Finset ℕ),
    Reach nW nE N d lead y → y ⊆ Finset.Icc 1 N
  | _, _, 0, _, _, y, h => by
    rw [Reach.eq_1] at h; subst h; simp
  | nW, nE, n + 1, d, true, y, h => by
    rw [Reach.eq_2] at h
    obtain ⟨i, j, -, -, -, -, -, -, -, h⟩ := h
    split_ifs at h with hA
    · obtain ⟨y', hy', rfl⟩ := h
      have := Reach_subset nW nE n _ _ y' hy'
      intro z hz
      simp only [Finset.mem_insert, shiftOut, Finset.mem_image] at hz
      rcases hz with rfl | ⟨w, hw, rfl⟩
      · simp
      · have := this hw; simp only [Finset.mem_Icc] at this ⊢; omega
    · obtain ⟨y', hy', rfl⟩ := h
      have := Reach_subset nW nE n _ _ y' hy'
      intro z hz
      simp only [shiftOut, Finset.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have := this hw; simp only [Finset.mem_Icc] at this ⊢; omega
  | nW, nE, n + 1, d, false, y, h => by
    rw [Reach.eq_3] at h
    obtain ⟨i, j, -, -, -, -, -, -, -, h⟩ := h
    split_ifs at h with hA
    · obtain ⟨y', hy', rfl⟩ := h
      have := Reach_subset nW nE n _ _ y' hy'
      intro z hz
      simp only [Finset.mem_insert, shiftOut, Finset.mem_image] at hz
      rcases hz with rfl | ⟨w, hw, rfl⟩
      · simp
      · have := this hw; simp only [Finset.mem_Icc] at this ⊢; omega
    · obtain ⟨y', hy', rfl⟩ := h
      have := Reach_subset nW nE n _ _ y' hy'
      intro z hz
      simp only [shiftOut, Finset.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have := this hw; simp only [Finset.mem_Icc] at this ⊢; omega


theorem Force_extract : ∀ (N : ℕ) (d : List Bool) (lead : Bool) (P : Finset ℕ → Prop),
    d ∈ deals N → Force false true N d lead P → ∃ y, Reach false true N d lead y ∧ P y
  | 0, _, _, _, _, h => ⟨∅, by rw [Reach.eq_1], h⟩
  | n + 1, d, true, P, hd, h => by
    rw [Force.eq_2] at h
    obtain ⟨i, hi1, hi2, -, h⟩ := h
    obtain ⟨j, hj1, hj2, hnr, hlm⟩ := ex_NormReplyE hd hi1 hi2
    have hh := h j hj1 hj2 hlm (fun _ => hnr)
    have hdel := (isDel_sub hd hi1 hi2 hj1 hj2).mem'
    by_cases hA : A (n + 1) d i j = 1
    · rw [ite_eq_left hA] at hh
      obtain ⟨y', hy', hP⟩ := Force_extract n _ _ _ hdel hh
      refine ⟨insert 1 (shiftOut y'), ?_, hP⟩
      rw [Reach.eq_2]
      exact ⟨i, j, hi1, hi2, hj1, hj2, fun h => absurd h (by simp), hlm, fun _ => hnr,
        by rw [ite_eq_left hA]; exact ⟨y', hy', rfl⟩⟩
    · rw [ite_eq_right hA] at hh
      obtain ⟨y', hy', hP⟩ := Force_extract n _ _ _ hdel hh
      refine ⟨shiftOut y', ?_, hP⟩
      rw [Reach.eq_2]
      exact ⟨i, j, hi1, hi2, hj1, hj2, fun h => absurd h (by simp), hlm, fun _ => hnr,
        by rw [ite_eq_right hA]; exact ⟨y', hy', rfl⟩⟩
  | n + 1, d, false, P, hd, h => by
    rw [Force.eq_3] at h
    obtain ⟨j, hj1, hj2, hnl⟩ := ex_NormLeadE hd (by omega : 1 ≤ n + 1)
    obtain ⟨i, hi1, hi2, hl, -, hh⟩ := h j hj1 hj2 (fun _ => hnl)
    have hdel := (isDel_sub hd hi1 hi2 hj1 hj2).mem'
    by_cases hA : A (n + 1) d i j = 1
    · rw [ite_eq_left hA] at hh
      obtain ⟨y', hy', hP⟩ := Force_extract n _ _ _ hdel hh
      refine ⟨insert 1 (shiftOut y'), ?_, hP⟩
      rw [Reach.eq_3]
      exact ⟨i, j, hi1, hi2, hj1, hj2, fun _ => hnl, hl, fun h => absurd h (by simp),
        by rw [ite_eq_left hA]; exact ⟨y', hy', rfl⟩⟩
    · rw [ite_eq_right hA] at hh
      obtain ⟨y', hy', hP⟩ := Force_extract n _ _ _ hdel hh
      refine ⟨shiftOut y', ?_, hP⟩
      rw [Reach.eq_3]
      exact ⟨i, j, hi1, hi2, hj1, hj2, fun _ => hnl, hl, fun h => absurd h (by simp),
        by rw [ite_eq_right hA]; exact ⟨y', hy', rfl⟩⟩

theorem Force_of_reach : ∀ (N : ℕ) (d : List Bool) (lead : Bool) (P : Finset ℕ → Prop),
    d ∈ deals N → (∀ y, Reach true false N d lead y → P y) → Force true false N d lead P
  | 0, _, _, _, _, h => h ∅ (by rw [Reach.eq_1])
  | n + 1, d, true, P, hd, h => by
    rw [Force.eq_2]
    obtain ⟨i, hi1, hi2, hnl⟩ := ex_NormLeadW hd (by omega : 1 ≤ n + 1)
    refine ⟨i, hi1, hi2, fun _ => hnl, fun j hj1 hj2 hlm _ => ?_⟩
    have hdel := (isDel_sub hd hi1 hi2 hj1 hj2).mem'
    by_cases hA : A (n + 1) d i j = 1
    · rw [ite_eq_left hA]
      refine Force_of_reach n _ _ _ hdel (fun y' hy' => h _ ?_)
      rw [Reach.eq_2]
      exact ⟨i, j, hi1, hi2, hj1, hj2, fun _ => hnl, hlm, fun h => absurd h (by simp),
        by rw [ite_eq_left hA]; exact ⟨y', hy', rfl⟩⟩
    · rw [ite_eq_right hA]
      refine Force_of_reach n _ _ _ hdel (fun y' hy' => h _ ?_)
      rw [Reach.eq_2]
      exact ⟨i, j, hi1, hi2, hj1, hj2, fun _ => hnl, hlm, fun h => absurd h (by simp),
        by rw [ite_eq_right hA]; exact ⟨y', hy', rfl⟩⟩
  | n + 1, d, false, P, hd, h => by
    rw [Force.eq_3]
    intro j hj1 hj2 _
    obtain ⟨i, hi1, hi2, hnr, hl⟩ := ex_NormReplyW hd hj1 hj2
    have hdel := (isDel_sub hd hi1 hi2 hj1 hj2).mem'
    refine ⟨i, hi1, hi2, hl, fun _ => hnr, ?_⟩
    by_cases hA : A (n + 1) d i j = 1
    · rw [ite_eq_left hA]
      refine Force_of_reach n _ _ _ hdel (fun y' hy' => h _ ?_)
      rw [Reach.eq_3]
      exact ⟨i, j, hi1, hi2, hj1, hj2, fun h => absurd h (by simp), hl, fun _ => hnr,
        by rw [ite_eq_left hA]; exact ⟨y', hy', rfl⟩⟩
    · rw [ite_eq_right hA]
      refine Force_of_reach n _ _ _ hdel (fun y' hy' => h _ ?_)
      rw [Reach.eq_3]
      exact ⟨i, j, hi1, hi2, hj1, hj2, fun h => absurd h (by simp), hl, fun _ => hnr,
        by rw [ite_eq_right hA]; exact ⟨y', hy', rfl⟩⟩



/-! ### `T_k` facts -/

theorem T_out (hk : (N : ℤ) ≤ k ∨ k ≤ -(N : ℤ)) : T N d k = 0 := by
  unfold T isum
  apply Whist.sumFrom_eq_zero
  intro i hi1 hi2
  apply A_out
  omega

theorem mono_W (hd : d ∈ deals N) {k' k : ℤ} (h1 : -(N : ℤ) < k') (hle : k' ≤ k) (hk : k < N)
    (hT : 0 ≤ T N d k) : 0 ≤ T N d k' := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hT
  · have := le_Hlo_of_T_nonneg hd (by omega) hk hT
    have := T_pos_of_lt_Hlo hd h1 (by omega : k' < Hlo N d)
    omega

theorem mono_E (hd : d ∈ deals N) {k' k : ℤ} (h1 : -(N : ℤ) < k') (hle : k' ≤ k)
    (hT : 0 < T N d k) : 0 < T N d k' := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hT
  · have hk : -(N : ℤ) < k ∧ k < N := by
      by_contra hc
      have := T_out (d := d) (N := N) (k := k) (by omega)
      omega
    have := le_Hlo_of_T_nonneg hd hk.1 hk.2 hT.le
    exact T_pos_of_lt_Hlo hd h1 (by omega : k' < Hlo N d)


theorem sumFrom_ge_term (f : ℤ → ℤ) (hf : ∀ p, 0 ≤ f p) : ∀ (c : ℕ) (lo p0 : ℤ), lo ≤ p0 →
    p0 < lo + c → f p0 ≤ sumFrom f lo c
  | 0, lo, p0, h1, h2 => by omega
  | c + 1, lo, p0, h1, h2 => by
    simp only [sumFrom]
    have hnn : 0 ≤ sumFrom f (lo + 1) c := by
      have := P82.sumFrom_mono (f := fun _ => (0 : ℤ)) (g := f) (lo := lo + 1) (c := c)
        (fun p _ _ => hf p)
      rw [P82.sumFrom_const] at this; simpa using this
    by_cases h : p0 = lo
    · subst h; have := hf p0; omega
    · have := sumFrom_ge_term f hf c (lo + 1) p0 (by omega) (by push_cast at h2 ⊢; omega)
      have := hf lo; omega

/-- A normal lead against any legal reply: `T_k ≥ 0` gives `T'_k > 0`. -/
theorem T_succ_of_normal {d d' : List Bool} {i j j' : ℤ} (hd : d ∈ deals (n + 1))
    (hdel : IsDel n d d' i j') (he : A (n + 1) d i j' = -1)
    (M1 : A (n + 1) d i j = -1) (hj1 : 1 ≤ j) (hj2 : j ≤ (n : ℤ) + 1)
    (M2 : ∀ p q : ℤ, 1 ≤ p → p ≤ (n : ℤ) + 1 → 1 ≤ q → q ≤ (n : ℤ) + 1 →
      q - p < j - i → A (n + 1) d p q = 1)
    {k : ℤ} (hk1 : -(n : ℤ) < k) (hk2 : k < n) (hT : 0 ≤ T (n + 1) d k) :
    0 < T n d' k := by
  have hi1 := hdel.i1
  have hi2 := hdel.i2
  have hj'1 := hdel.j1
  have hj'2 := hdel.j2
  have hjj : j ≤ j' := by
    by_contra hlt
    have h1 : A (n + 1) d i (j - 1) = 1 := M2 i (j - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have := A_mono hd (i := i) (j := j - 1) (i' := i) (j' := j') (by omega) le_rfl (by omega)
      (by omega) (by omega) (by omega) h1
    omega
  by_cases hk : j - i ≤ k
  · obtain ⟨C, hC⟩ := P82.exists_prof hd
    obtain ⟨C', hC'⟩ := P82.exists_prof hdel.mem'
    have hCi : C i < j := by
      by_contra hlt
      have := ((hC i (by omega) (by omega)).2.2 j (by omega) (by omega)).2 (by omega)
      omega
    have hg : ∀ p : ℤ, 1 ≤ p → p ≤ (n : ℤ) → (C (P82.sg i p) - P82.sg i p) ≤ C' p - p := by
      intro p hp1 hp2
      rw [P82.prof_del hdel hC hC' hp1 hp2]
      by_cases hpi : p < i
      · have hs : P82.sg i p = p := by unfold P82.sg; simp [hpi]
        rw [hs]
        have : ¬ j' ≤ C p := by
          intro hle
          have h1 := ((hC p (by omega) (by omega)).2.2 j' (by omega) (by omega)).2 hle
          have : A (n + 1) d i j' = 1 := A_mono hd hp1 (by omega) (by omega) (by omega) le_rfl
            (by omega) h1
          omega
        simp [this]
      · have hs : P82.sg i p = p + 1 := by unfold P82.sg; simp [hpi]
        rw [hs]
        split_ifs <;> omega
    have h1 := P82.T_ge hdel hC' (k := k) (by omega) (by omega) (fun p => C p - p) hg
    have h2 := P82.T_Nc hd hC (k := k) (by omega) (by omega)
    have h3 : ¬ k ≤ C i - i := by omega
    simp only [h3, ite_false] at h1
    omega
  · have hnn : ∀ p : ℤ, 0 ≤ A n d' p (p + k) := by
      intro p
      by_cases hq : 1 ≤ p ∧ p ≤ n ∧ 1 ≤ p + k ∧ p + k ≤ n
      · rw [hdel.entry p (p + k) hq.1 hq.2.1 hq.2.2.1 hq.2.2.2]
        have := M2 (if p < i then p else p + 1) (if p + k < j' then p + k else p + k + 1)
          (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
          (by split_ifs <;> omega) (by split_ifs <;> omega)
        omega
      · rw [A_out (by omega)]
    have hp0 : A n d' (max 1 (1 - k)) (max 1 (1 - k) + k) = 1 := by
      have hq : 1 ≤ max 1 (1 - k) ∧ max 1 (1 - k) ≤ n ∧ 1 ≤ max 1 (1 - k) + k ∧
          max 1 (1 - k) + k ≤ n := by omega
      rw [hdel.entry _ _ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2]
      have := M2 (if max 1 (1 - k) < i then max 1 (1 - k) else max 1 (1 - k) + 1)
        (if max 1 (1 - k) + k < j' then max 1 (1 - k) + k else max 1 (1 - k) + k + 1)
        (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
        (by split_ifs <;> omega) (by split_ifs <;> omega)
      have := A_pm hd (i := if max 1 (1 - k) < i then max 1 (1 - k) else max 1 (1 - k) + 1)
        (j := if max 1 (1 - k) + k < j' then max 1 (1 - k) + k else max 1 (1 - k) + k + 1)
        (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
        (by split_ifs <;> omega)
      omega
    unfold T isum
    rw [show ((n : ℤ) + 1 - 1).toNat = n by omega]
    have := sumFrom_ge_term (fun p => A n d' p (p + k)) hnn n 1 (max 1 (1 - k)) (by omega)
      (by omega)
    omega


/-! ### The three one-trick transitions, in terms of the signs of `T_k` -/

theorem HT1 {d d' : List Bool} {i j0 j' : ℤ} (hd : d ∈ deals (n + 1)) (hdel : IsDel n d d' i j')
    (he : A (n + 1) d i j' = -1) (M1 : A (n + 1) d i j0 = -1)
    (hmin : ∀ p q : ℤ, 1 ≤ p → p ≤ (n : ℤ) + 1 → 1 ≤ q → q ≤ (n : ℤ) + 1 →
      A (n + 1) d p q = -1 → j0 - i ≤ q - p)
    {k k' : ℤ} (hk'1 : -(n : ℤ) < k') (hk'2 : k' < n) (hkk : k' ≤ k) (hk : k < n + 1)
    (hT : 0 ≤ T (n + 1) d k) : 0 < T n d' k' := by
  have hj01 : 1 ≤ j0 := by
    by_contra h; unfold A at M1; rw [ite_eq_right (by omega)] at M1; omega
  have hj02 : j0 ≤ (n : ℤ) + 1 := by
    by_contra h; unfold A at M1; rw [ite_eq_right (by omega)] at M1; omega
  have M2 : ∀ p q : ℤ, 1 ≤ p → p ≤ (n : ℤ) + 1 → 1 ≤ q → q ≤ (n : ℤ) + 1 →
      q - p < j0 - i → A (n + 1) d p q = 1 := by
    intro p q hp1 hp2 hq1 hq2 hlt
    rcases A_pm hd hp1 hp2 hq1 hq2 with h | h
    · exact h
    · have := hmin p q hp1 hp2 hq1 hq2 h; omega
  have hT' := mono_W hd (k' := k') (k := k) (by omega) hkk hk hT
  exact T_succ_of_normal hd hdel he M1 hj01 hj02 M2 hk'1 hk'2 hT'

theorem HT2 {d d' : List Bool} {j : ℤ} (hd : d ∈ deals (n + 1)) (hdel : IsDel n d d' 1 j)
    (hcol : A (n + 1) d (n + 1) j = -1) {k k' : ℤ} (hk'1 : -(n : ℤ) < k') (hk'2 : k' < n)
    (hkk : k' - 1 ≤ k) (hT : 0 < T (n + 1) d k) : 0 < T n d' k' := by
  have h1 := mono_E hd (k' := k' - 1) (k := k) (by omega) hkk hT
  have h2 := P82.TC2 hd hdel hcol (k := k') (by omega) (by omega)
  omega

theorem HT3 {d d' : List Bool} {i j : ℤ} (hd : d ∈ deals (n + 1)) (hdel : IsDel n d d' i j)
    (hi : A (n + 1) d i j = 1) (hmin : ∀ p : ℤ, 1 ≤ p → p < i → A (n + 1) d p j = -1)
    {k k' : ℤ} (hk'1 : -(n : ℤ) < k') (hk'2 : k' < n) (hkk : k' ≤ k)
    (hT : 0 < T (n + 1) d k) : 0 ≤ T n d' k' := by
  have h1 := mono_E hd (k' := k') (k := k) (by omega) hkk hT
  have h2 := P82.TC3 hd hdel hi hmin (k := k') (by omega) (by omega)
  omega

/-- East leads a card West cannot beat and West plays his smallest card: `T_{n-1} ≤ 0`. -/
theorem HT2_top {d d' : List Bool} {j : ℤ} (hd : d ∈ deals (n + 1)) (hdel : IsDel n d d' 1 j)
    (hcol : A (n + 1) d (n + 1) j = -1) : T (n + 1) d (n - 1) ≤ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num]; exact (T_out (by omega)).le
  · have h2 := P82.TC2 hd hdel hcol (k := n) (by omega) le_rfl
    have : T n d' n = 0 := T_out (by omega)
    simpa [this] using h2

/-- Net score of West (tricks won minus tricks lost) over the last `m` of `N` tricks. -/
def sig (N m : ℕ) (y : Finset ℕ) : ℤ := 2 * ((y.filter (fun t => N - m < t)).card : ℤ) - m

theorem card_filter_shiftOut (y : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((shiftOut y).filter p).card = (y.filter (fun t => p (t + 1))).card := by
  unfold shiftOut
  rw [Finset.filter_image, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]

theorem sig_shift {n m : ℕ} (y : Finset ℕ) (hm : m ≤ n) :
    sig (n + 1) m (shiftOut y) = sig n m y := by
  unfold sig
  rw [card_filter_shiftOut]
  have : ∀ t : ℕ, (n + 1 - m < t + 1) ↔ (n - m < t) := fun t => by omega
  simp only [this]

theorem sig_shift_ins {n m : ℕ} (y : Finset ℕ) (hm : m ≤ n) :
    sig (n + 1) m (insert 1 (shiftOut y)) = sig n m y := by
  unfold sig
  have h1 : 1 ∉ (shiftOut y).filter (fun t => n + 1 - m < t) := by
    simp only [Finset.mem_filter]; omega
  have : (insert 1 (shiftOut y)).filter (fun t => n + 1 - m < t) =
      (shiftOut y).filter (fun t => n + 1 - m < t) := by
    rw [Finset.filter_insert, ite_eq_right (by omega)]
  rw [this, card_filter_shiftOut]
  have : ∀ t : ℕ, (n + 1 - m < t + 1) ↔ (n - m < t) := fun t => by omega
  simp only [this]

theorem sig_full_lose {n : ℕ} (y : Finset ℕ) (hy : ∀ t ∈ y, 1 ≤ t) :
    sig (n + 1) (n + 1) (shiftOut y) = sig n n y - 1 := by
  unfold sig
  rw [card_filter_shiftOut]
  have e : ∀ (N : ℕ), (y.filter (fun t => N - N < t)) = y := fun N => by
    apply Finset.filter_true_of_mem; intro t ht; have := hy t ht; omega
  have e2 : (y.filter (fun t => n + 1 - (n + 1) < t + 1)) = y := by
    apply Finset.filter_true_of_mem; intro t ht; omega
  rw [e2, e n]; push_cast; ring

theorem sig_full_win {n : ℕ} (y : Finset ℕ) (hy : ∀ t ∈ y, 1 ≤ t) :
    sig (n + 1) (n + 1) (insert 1 (shiftOut y)) = sig n n y + 1 := by
  unfold sig
  have e : (insert 1 (shiftOut y)).filter (fun t => n + 1 - (n + 1) < t) = insert 1 (shiftOut y) := by
    apply Finset.filter_true_of_mem; intro t ht; simp only [Finset.mem_insert, shiftOut, Finset.mem_image] at ht
    omega
  have h1 : 1 ∉ shiftOut y := by
    simp only [shiftOut, Finset.mem_image]; rintro ⟨a, ha, h⟩; have := hy a ha; omega
  have e3 : (y.filter (fun t => n - n < t)) = y := by
    apply Finset.filter_true_of_mem; intro t ht; have := hy t ht; omega
  rw [e, Finset.card_insert_of_notMem h1, e3]
  unfold shiftOut
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  push_cast; ring

/-- Thresholds: West, normal strategy, guarantees a net score `≥ u` over the last `m` tricks iff
`T_{kW N u} ≥ 0` (West on lead), resp. iff `T_{kE N u} > 0` (East on lead), for `u ≡ m (mod 2)`.
With `c` the largest number `≤ u` congruent to `N` (for `kW`), resp. not congruent to `N` (for
`kE`) modulo 2: `κ = c` if `c ≤ 0` and `c - 1` otherwise. (Found numerically; checked for
all deals with `N ≤ 7` before proving.) -/
def clip (c : ℤ) : ℤ := if c ≤ 0 then c else c - 1
def kW (N : ℕ) (u : ℤ) : ℤ := clip (if (u - N) % 2 = 0 then u else u - 1)
def kE (N : ℕ) (u : ℤ) : ℤ := clip (if (u - N) % 2 = 0 then u - 1 else u)

theorem ar_W_un (n m : ℕ) (u : ℤ) (hm : m ≤ n) (hp : (u - m) % 2 = 0) (h1 : -(m : ℤ) < u)
    (h2 : u ≤ m) :
    kE n u ≤ kW (n + 1) u ∧ -(n : ℤ) < kE n u ∧ kE n u < n ∧ kW (n + 1) u < n + 1 := by
  unfold kE kW clip; push_cast; split_ifs <;> omega

theorem ar_W_sh (n : ℕ) (u : ℤ) (hp : (u - ((n + 1 : ℕ) : ℤ)) % 2 = 0)
    (h1 : -((n + 1 : ℕ) : ℤ) < u) (h2 : u + 1 ≤ n) :
    kE n (u + 1) ≤ kW (n + 1) u ∧ -(n : ℤ) < kE n (u + 1) ∧ kE n (u + 1) < n ∧
      kW (n + 1) u < n + 1 := by
  unfold kE kW clip; push_cast at *; split_ifs <;> omega

theorem ar_E2_un (n m : ℕ) (u : ℤ) (hm : m ≤ n) (hp : (u - m) % 2 = 0) (h1 : -(m : ℤ) < u)
    (h2 : u ≤ m) : kE n u ≤ kE (n + 1) u + 1 ∧ -(n : ℤ) < kE n u ∧ kE n u < n := by
  unfold kE clip; push_cast; split_ifs <;> omega

theorem ar_E2_sh (n : ℕ) (u : ℤ) (hp : (u - ((n + 1 : ℕ) : ℤ)) % 2 = 0)
    (h1 : -((n + 1 : ℕ) : ℤ) < u) (h2 : u + 1 ≤ n) :
    kE n (u + 1) ≤ kE (n + 1) u + 1 ∧ -(n : ℤ) < kE n (u + 1) ∧ kE n (u + 1) < n := by
  unfold kE clip; push_cast at *; split_ifs <;> omega

theorem ar_E3_un (n m : ℕ) (u : ℤ) (hm : m ≤ n) (hp : (u - m) % 2 = 0) (h1 : -(m : ℤ) < u)
    (h2 : u ≤ m) : kW n u ≤ kE (n + 1) u ∧ -(n : ℤ) < kW n u ∧ kW n u < n := by
  unfold kE kW clip; push_cast; split_ifs <;> omega

theorem ar_E3_sh (n : ℕ) (u : ℤ) (hp : (u - ((n + 1 : ℕ) : ℤ)) % 2 = 0)
    (h1 : -((n + 1 : ℕ) : ℤ) < u) (h2 : u ≤ n + 1) (h3 : -(n : ℤ) < u - 1) :
    u - 1 ≤ n ∧ kW n (u - 1) ≤ kE (n + 1) u ∧ -(n : ℤ) < kW n (u - 1) ∧ kW n (u - 1) < n := by
  unfold kE kW clip; push_cast at *; split_ifs <;> omega

theorem ar_dW (N m : ℕ) (u : ℤ) (hm : m ≤ N) (hp : (u - m) % 2 = 0) (h1 : -(m : ℤ) < u)
    (h2 : u ≤ m) (h3 : -(m : ℤ) < 2 - u) :
    kW N u ≤ -kE N (2 - u) ∧ -(N : ℤ) < kW N u ∧ kW N u < N ∧ -(N : ℤ) < -kE N (2 - u) ∧
      -kE N (2 - u) < N := by
  unfold kE kW clip; split_ifs <;> omega

theorem ar_dE (N m : ℕ) (u : ℤ) (hm : m ≤ N) (hp : (u - m) % 2 = 0) (h1 : -(m : ℤ) < u)
    (h2 : u ≤ m) (h3 : -(m : ℤ) < 2 - u) :
    kE N u ≤ -kW N (2 - u) ∧ -(N : ℤ) < kE N u ∧ kE N u < N ∧ -(N : ℤ) < -kW N (2 - u) ∧
      -kW N (2 - u) < N := by
  unfold kE kW clip; split_ifs <;> omega


/-! ### The family theorem

`ReqW`/`ReqE` are the `T`-sign conditions above (trivially true for `u ≤ -m`); `famW` says that
under them every play in which West is normal ends with `sig N m y ≥ u`. -/

def ReqW (N : ℕ) (d : List Bool) (m : ℕ) (u : ℤ) : Prop :=
  u ≤ -(m : ℤ) ∨ (u ≤ m ∧ 0 ≤ T N d (kW N u))

def ReqE (N : ℕ) (d : List Bool) (m : ℕ) (u : ℤ) : Prop :=
  u ≤ -(m : ℤ) ∨ (u ≤ m ∧ 0 < T N d (kE N u))

def ReqL (N : ℕ) (d : List Bool) : Bool → ℕ → ℤ → Prop
  | true => ReqW N d
  | false => ReqE N d

theorem allones_sub {d d' : List Bool} {i j : ℤ} (hdel : IsDel n d d' i j)
    (hall : ∀ p q : ℤ, 1 ≤ p → p ≤ (n : ℤ) + 1 → 1 ≤ q → q ≤ (n : ℤ) + 1 → A (n + 1) d p q = 1)
    (k : ℤ) : 0 ≤ T n d' k := by
  apply P82.T_nonneg_of
  intro p hp1 hp2
  by_cases hq : 1 ≤ p + k ∧ p + k ≤ n
  · rw [hdel.entry p (p + k) hp1 hp2 hq.1 hq.2]
    rw [hall _ _ (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega)]
    omega
  · rw [A_out (by omega)]

theorem famW : ∀ (N : ℕ) (d : List Bool) (lead : Bool) (y : Finset ℕ), d ∈ deals N →
    Reach true false N d lead y → ∀ m : ℕ, m ≤ N → ∀ u : ℤ, (u - m) % 2 = 0 →
    ReqL N d lead m u → u ≤ sig N m y
  | 0, d, lead, y, hd, h, m, hm, u, hp, hr => by
    rw [Reach.eq_1] at h; subst h
    have : m = 0 := by omega
    subst this
    unfold sig
    cases lead <;> simp only [ReqL, ReqW, ReqE] at hr <;> rcases hr with h | h <;> simp <;> omega
  | n + 1, d, true, y, hd, h, m, hm, u, hp, hr => by
    rw [Reach.eq_2] at h
    obtain ⟨i, j, hi1, hi2, hj1, hj2, hnl, hlm, -, h⟩ := h
    have hnl := hnl rfl
    have hdel := isDel_sub hd hi1 hi2 hj1 hj2
    rcases hnl with hall | ⟨j0, hj01, hj02, hAj0, hmin⟩
    · -- all West cards high
      have hA : A (n + 1) d i j = 1 := hall i j hi1 hi2 hj1 hj2
      rw [ite_eq_left hA] at h
      obtain ⟨y', hy', rfl⟩ := h
      have hsub := Reach_subset _ _ _ _ _ _ hy'
      have hpos : ∀ t ∈ y', 1 ≤ t := fun t ht => (Finset.mem_Icc.1 (hsub ht)).1
      have hT := allones_sub hdel hall
      simp only [ReqL, ReqW] at hr
      by_cases hmn : m ≤ n
      · rw [sig_shift_ins _ hmn]
        refine famW n _ true y' hdel.mem' hy' m hmn u hp ?_
        simp only [ReqL, ReqW]
        rcases hr with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.1, hT _⟩
      · have hmN : m = n + 1 := by omega
        subst hmN
        rw [sig_full_win _ hpos]
        have := famW n _ true y' hdel.mem' hy' n le_rfl (u - 1) (by push_cast at hp; omega) (by
          simp only [ReqL, ReqW]
          have : u ≤ n + 1 := by rcases hr with h | h <;> push_cast at h <;> omega
          exact Or.inr ⟨by omega, hT _⟩)
        omega
    · -- a normal lead: West loses the trick
      have hAj : A (n + 1) d i j = -1 := hlm ⟨j0, hj01, hj02, hAj0⟩
      rw [ite_eq_right (by omega)] at h
      obtain ⟨y', hy', rfl⟩ := h
      have hsub := Reach_subset _ _ _ _ _ _ hy'
      have hpos : ∀ t ∈ y', 1 ≤ t := fun t ht => (Finset.mem_Icc.1 (hsub ht)).1
      simp only [ReqL, ReqW] at hr
      by_cases hmn : m ≤ n
      · rw [sig_shift _ hmn]
        refine famW n _ false y' hdel.mem' hy' m hmn u hp ?_
        simp only [ReqL, ReqE]
        by_cases hlow : u ≤ -(m : ℤ)
        · exact Or.inl hlow
        · have hu : u ≤ m := by rcases hr with h | h; omega; exact h.1
          have hT : 0 ≤ T (n + 1) d (kW (n + 1) u) := by
            rcases hr with h | h; omega; exact h.2
          obtain ⟨a1, a2, a3, a4⟩ := ar_W_un n m u hmn hp (by omega) hu
          exact Or.inr ⟨hu, HT1 hd hdel hAj hAj0 hmin a2 a3 a1 a4 hT⟩
      · have hmN : m = n + 1 := by omega
        subst hmN
        rw [sig_full_lose _ hpos]
        have hu : u ≤ n + 1 := by rcases hr with h | h <;> push_cast at h <;> omega
        by_cases hlow : u + 1 ≤ -(n : ℤ)
        · have := famW n _ false y' hdel.mem' hy' n le_rfl (u + 1) (by push_cast at hp; omega)
            (Or.inl hlow)
          omega
        · have hT : 0 ≤ T (n + 1) d (kW (n + 1) u) := by
            rcases hr with h | h
            · push_cast at h; omega
            · exact h.2
          have hun : u + 1 ≤ n := by
            by_contra hc
            have hu' : u = n + 1 := by push_cast at hp; omega
            subst hu'
            have hk : kW (n + 1) ((n : ℤ) + 1) = n := by
              unfold kW clip; push_cast; split_ifs <;> omega
            rw [hk] at hT
            have := T_top (d := d) (n := n + 1) (by omega)
            push_cast at this
            rw [show (n : ℤ) + 1 - 1 = n by ring] at this
            have h1 := A_mono_row hd (r := 1) (r' := i) (c := (n : ℤ) + 1) le_rfl hi1 hi2
              (by omega) (by omega)
            have h2 := A_anti_col hd (r := i) (c := j0) (c' := (n : ℤ) + 1) hi1 hi2 hj01 (by push_cast at hj02; omega)
              (by omega)
            omega
          obtain ⟨a1, a2, a3, a4⟩ := ar_W_sh n u (by push_cast at hp ⊢; omega) (by push_cast; omega) hun
          have := famW n _ false y' hdel.mem' hy' n le_rfl (u + 1) (by push_cast at hp; omega)
            (Or.inr ⟨hun, HT1 hd hdel hAj hAj0 hmin a2 a3 a1 a4 hT⟩)
          omega
  | n + 1, d, false, y, hd, h, m, hm, u, hp, hr => by
    rw [Reach.eq_3] at h
    obtain ⟨i, j, hi1, hi2, hj1, hj2, -, hl, hnr, h⟩ := h
    have hnr := hnr rfl
    have hdel := isDel_sub hd hi1 hi2 hj1 hj2
    simp only [ReqL, ReqE] at hr
    by_cases hcol : ∃ p : ℤ, 1 ≤ p ∧ p ≤ n + 1 ∧ A (n + 1) d p j = 1
    · -- West beats the lead with the cheapest card
      obtain ⟨hAij, hmin⟩ := hnr.1 hcol
      rw [ite_eq_left hAij] at h
      obtain ⟨y', hy', rfl⟩ := h
      have hsub := Reach_subset _ _ _ _ _ _ hy'
      have hpos : ∀ t ∈ y', 1 ≤ t := fun t ht => (Finset.mem_Icc.1 (hsub ht)).1
      have hmin' : ∀ p : ℤ, 1 ≤ p → p < i → A (n + 1) d p j = -1 := by
        intro p hp1 hp2
        rcases A_pm hd hp1 (by omega) hj1 hj2 with h' | h'
        · have := hmin p hp1 (by omega) h'; omega
        · exact h'
      by_cases hmn : m ≤ n
      · rw [sig_shift_ins _ hmn]
        refine famW n _ true y' hdel.mem' hy' m hmn u hp ?_
        simp only [ReqL, ReqW]
        by_cases hlow : u ≤ -(m : ℤ)
        · exact Or.inl hlow
        · have hu : u ≤ m := by rcases hr with h | h; omega; exact h.1
          have hT : 0 < T (n + 1) d (kE (n + 1) u) := by
            rcases hr with h | h; omega; exact h.2
          obtain ⟨a1, a2, a3⟩ := ar_E3_un n m u hmn hp (by omega) hu
          exact Or.inr ⟨hu, HT3 hd hdel hAij hmin' a2 a3 a1 hT⟩
      · have hmN : m = n + 1 := by omega
        subst hmN
        rw [sig_full_win _ hpos]
        have hu : u ≤ n + 1 := by rcases hr with h | h <;> push_cast at h <;> omega
        by_cases hlow : u - 1 ≤ -(n : ℤ)
        · have := famW n _ true y' hdel.mem' hy' n le_rfl (u - 1) (by push_cast at hp; omega)
            (Or.inl hlow)
          omega
        · have hT : 0 < T (n + 1) d (kE (n + 1) u) := by
            rcases hr with h | h
            · push_cast at h; omega
            · exact h.2
          obtain ⟨b0, a1, a2, a3⟩ := ar_E3_sh n u (by push_cast at hp ⊢; omega)
            (by rcases hr with h | h <;> push_cast at h ⊢ <;> omega) hu (by omega)
          have := famW n _ true y' hdel.mem' hy' n le_rfl (u - 1) (by push_cast at hp; omega)
            (Or.inr ⟨b0, HT3 hd hdel hAij hmin' a2 a3 a1 hT⟩)
          omega
    · -- West cannot beat the lead: smallest card
      push Not at hcol
      have hcol' : ∀ p : ℤ, 1 ≤ p → p ≤ n + 1 → A (n + 1) d p j = -1 := by
        intro p hp1 hp2
        rcases A_pm hd hp1 hp2 hj1 hj2 with h' | h'
        · exact absurd h' (hcol p hp1 hp2)
        · exact h'
      have hi : i = 1 := hnr.2 hcol'
      subst hi
      have hAij : A (n + 1) d 1 j = -1 := hcol' 1 le_rfl (by omega)
      rw [ite_eq_right (by omega)] at h
      obtain ⟨y', hy', rfl⟩ := h
      have hsub := Reach_subset _ _ _ _ _ _ hy'
      have hpos : ∀ t ∈ y', 1 ≤ t := fun t ht => (Finset.mem_Icc.1 (hsub ht)).1
      have hlast := hcol' (n + 1) (by omega) (by omega)
      by_cases hmn : m ≤ n
      · rw [sig_shift _ hmn]
        refine famW n _ false y' hdel.mem' hy' m hmn u hp ?_
        simp only [ReqL, ReqE]
        by_cases hlow : u ≤ -(m : ℤ)
        · exact Or.inl hlow
        · have hu : u ≤ m := by rcases hr with h | h; omega; exact h.1
          have hT : 0 < T (n + 1) d (kE (n + 1) u) := by
            rcases hr with h | h; omega; exact h.2
          obtain ⟨a1, a2, a3⟩ := ar_E2_un n m u hmn hp (by omega) hu
          exact Or.inr ⟨hu, HT2 hd hdel hlast a2 a3 (by omega) hT⟩
      · have hmN : m = n + 1 := by omega
        subst hmN
        rw [sig_full_lose _ hpos]
        have hu : u ≤ n + 1 := by rcases hr with h | h <;> push_cast at h <;> omega
        by_cases hlow : u + 1 ≤ -(n : ℤ)
        · have := famW n _ false y' hdel.mem' hy' n le_rfl (u + 1) (by push_cast at hp; omega)
            (Or.inl hlow)
          omega
        · have hT : 0 < T (n + 1) d (kE (n + 1) u) := by
            rcases hr with h | h
            · push_cast at h; omega
            · exact h.2
          have hun : u + 1 ≤ n := by
            by_contra hc
            have hu' : u = n + 1 := by push_cast at hp; omega
            subst hu'
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · have hk : kE (0 + 1) (((0 : ℕ) : ℤ) + 1) = 0 := by
                unfold kE clip; norm_num
              have hT' : 0 < T 1 d 0 := by
                have := hT; rw [hk] at this; exact this
              have h3 : T 1 d 0 = A 1 d 1 1 := by
                have := T_top (d := d) (n := 1) (by omega); simpa using this
              have hj : j = 1 := by omega
              subst hj
              have h2 : A 1 d 1 1 = -1 := hlast
              omega
            · have hk : kE (n + 1) ((n : ℤ) + 1) = (n : ℤ) - 1 := by
                unfold kE clip; push_cast; split_ifs <;> omega
              rw [hk] at hT
              have := HT2_top hd hdel hlast
              omega
          obtain ⟨a1, a2, a3⟩ := ar_E2_sh n u (by push_cast at hp ⊢; omega) (by push_cast; omega) hun
          have := famW n _ false y' hdel.mem' hy' n le_rfl (u + 1) (by push_cast at hp; omega)
            (Or.inr ⟨hun, HT2 hd hdel hlast a2 a3 (by omega) hT⟩)
          omega

/-! ### Swapping the hands -/

theorem isum_neg' (lo hi : Int) (f : Int → Int) :
    isum lo hi (fun i => -f i) = -isum lo hi f := by
  unfold isum
  generalize (hi + 1 - lo).toNat = c
  induction c generalizing lo with
  | zero => rfl
  | succ c ih => simp only [sumFrom, ih]; ring

theorem isum_congr' {lo hi : Int} {f g : Int → Int} (h : ∀ i, f i = g i) :
    isum lo hi f = isum lo hi g := by
  rw [show f = g from funext h]

theorem isum_ext' {a b a' b' : Int} {g : Int → Int} (h1 : a ≤ a') (h2 : a' ≤ b' + 1)
    (h3 : b' ≤ b) (hz : ∀ i, (i < a' ∨ b' < i) → g i = 0) : isum a b g = isum a' b' g := by
  have h : (b + 1 - a).toNat = (a' - a).toNat + ((b' + 1 - a').toNat + (b - b').toNat) := by omega
  have e1 : a + ((a' - a).toNat : Int) = a' := by omega
  have e2 : a' + ((b' + 1 - a').toNat : Int) = b' + 1 := by omega
  have hA : sumFrom g a (a' - a).toNat = 0 :=
    Whist.sumFrom_eq_zero fun i hi1 hi2 => hz i (Or.inl (by omega))
  have hC : sumFrom g (b' + 1) (b - b').toNat = 0 :=
    Whist.sumFrom_eq_zero fun i hi1 hi2 => hz i (Or.inr (by omega))
  unfold isum
  rw [h, Whist.sumFrom_add, Whist.sumFrom_add, hA, e1, e2, hC]
  simp

theorem T_swap (hd : d ∈ deals n) (k : Int) : T n (d.map not) k = -T n d (-k) := by
  unfold T
  have e1 : (isum 1 n fun i => A n (d.map not) i (i + k)) =
      -isum 1 n (fun i => A n d (i + k) i) := by
    rw [← isum_neg']; exact isum_congr' fun i => A_map_not hd _ _
  rw [e1, neg_inj]
  set g : Int → Int := fun m => A n d m (m + -k) with hg
  have e2 : (isum 1 n fun i => A n d (i + k) i) = isum (1 + k) (n + k) g := by
    unfold isum
    rw [show ((n : Int) + k + 1 - (1 + k)).toNat = ((n : Int) + 1 - 1).toNat by omega,
      Whist.sumFrom_shift]
    refine congrArg (fun f => sumFrom f 1 _) (funext fun i => ?_)
    simp only [hg]; congr 1; ring
  rw [e2]
  have z1 : ∀ i, (i < 1 ∨ (n : Int) < i) → g i = 0 := fun i hi => A_out (by omega)
  have z2 : ∀ i, (i < 1 + k ∨ (n : Int) + k < i) → g i = 0 := fun i hi => A_out (by omega)
  rw [← isum_ext' (a := min 1 (1 + k)) (b := max n (n + k)) (a' := 1 + k) (b' := n + k)
      (by omega) (by omega) (by omega) z2,
    isum_ext' (a := min 1 (1 + k)) (b := max n (n + k)) (a' := 1) (b' := n) (by omega)
      (by omega) (by omega) z1]

/-- The dichotomy: either West-normal guarantees `σ_m ≥ u`, or (after swapping the hands)
East-normal guarantees `σ_m ≤ u - 2`. -/
theorem dichW {N : ℕ} (hd : d ∈ deals N) (m : ℕ) (hm : m ≤ N) (u : ℤ) (hp : (u - m) % 2 = 0)
    (h : ¬ ReqW N d m u) : ReqE N (d.map not) m (2 - u) := by
  unfold ReqW at h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  by_cases hl : 2 - u ≤ -(m : ℤ)
  · exact Or.inl hl
  · have hu : u ≤ m := by omega
    have hT := h2 hu
    obtain ⟨a1, a2, a3, a4, a5⟩ := ar_dW N m u hm hp h1 hu (by omega)
    refine Or.inr ⟨by omega, ?_⟩
    rw [T_swap hd]
    by_contra hc
    have := mono_W hd (k' := kW N u) (k := -kE N (2 - u)) a2 a1 a5 (by omega)
    omega

theorem dichE {N : ℕ} (hd : d ∈ deals N) (m : ℕ) (hm : m ≤ N) (u : ℤ) (hp : (u - m) % 2 = 0)
    (h : ¬ ReqE N d m u) : ReqW N (d.map not) m (2 - u) := by
  unfold ReqE at h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  by_cases hl : 2 - u ≤ -(m : ℤ)
  · exact Or.inl hl
  · have hu : u ≤ m := by omega
    have hT := h2 hu
    obtain ⟨a1, a2, a3, a4, a5⟩ := ar_dE N m u hm hp h1 hu (by omega)
    refine Or.inr ⟨by omega, ?_⟩
    rw [T_swap hd]
    by_contra hc
    have := mono_E hd (k' := kE N u) (k := -kW N (2 - u)) a2 a1 (by omega)
    omega

/-! ### Swapping and `sub`, `Reach` -/

theorem del2_map_not (a b : ℕ) : ∀ (s : ℕ) (p : List Bool),
    del2 a b s (p.map not) = (del2 a b s p).map not
  | _, [] => rfl
  | s, x :: xs => by
    simp only [List.map_cons, del2]
    split_ifs
    · exact del2_map_not a b (s + 1) xs
    · simp [del2_map_not a b (s + 1) xs]

theorem del2_comm (a b : ℕ) : ∀ (s : ℕ) (p : List Bool), del2 a b s p = del2 b a s p
  | _, [] => rfl
  | s, x :: xs => by
    simp only [del2]
    have : (s = a ∨ s = b) ↔ (s = b ∨ s = a) := or_comm
    simp only [this]
    split_ifs
    · exact del2_comm a b (s + 1) xs
    · rw [del2_comm a b (s + 1) xs]

theorem sub_map_not (i j : ℤ) : sub (d.map not) j i = (sub d i j).map not := by
  unfold sub wCard eCard
  rw [leaderHand_map_not, followerHand_map_not, del2_map_not, del2_comm]

theorem normLeadW_swap {N : ℕ} (hd : d ∈ deals N) (i : ℤ) :
    NormLeadW N d i ↔ NormLeadE N (d.map not) i := by
  unfold NormLeadW NormLeadE
  simp only [A_map_not hd]
  constructor
  · rintro (h | ⟨j, h1, h2, h3, h4⟩)
    · left; intro p q hp1 hp2 hq1 hq2; have := h q p hq1 hq2 hp1 hp2; omega
    · right
      refine ⟨j, h1, h2, by omega, fun p q hp1 hp2 hq1 hq2 h5 => ?_⟩
      have := h4 q p hq1 hq2 hp1 hp2 (by omega); omega
  · rintro (h | ⟨j, h1, h2, h3, h4⟩)
    · left; intro p q hp1 hp2 hq1 hq2; have := h q p hq1 hq2 hp1 hp2; omega
    · right
      refine ⟨j, h1, h2, by omega, fun p q hp1 hp2 hq1 hq2 h5 => ?_⟩
      have := h4 q p hq1 hq2 hp1 hp2 (by omega); omega

theorem normLeadE_swap {N : ℕ} (hd : d ∈ deals N) (j : ℤ) :
    NormLeadE N d j ↔ NormLeadW N (d.map not) j := by
  unfold NormLeadW NormLeadE
  simp only [A_map_not hd]
  constructor
  · rintro (h | ⟨j, h1, h2, h3, h4⟩)
    · left; intro p q hp1 hp2 hq1 hq2; have := h q p hq1 hq2 hp1 hp2; omega
    · right
      refine ⟨j, h1, h2, by omega, fun p q hp1 hp2 hq1 hq2 h5 => ?_⟩
      have := h4 q p hq1 hq2 hp1 hp2 (by omega); omega
  · rintro (h | ⟨j, h1, h2, h3, h4⟩)
    · left; intro p q hp1 hp2 hq1 hq2; have := h q p hq1 hq2 hp1 hp2; omega
    · right
      refine ⟨j, h1, h2, by omega, fun p q hp1 hp2 hq1 hq2 h5 => ?_⟩
      have := h4 q p hq1 hq2 hp1 hp2 (by omega); omega

theorem legalM_swap {N : ℕ} (hd : d ∈ deals N) (i j : ℤ) :
    LegalM N d i j ↔ LegalW N (d.map not) j i := by
  unfold LegalM LegalW
  simp only [A_map_not hd]
  constructor
  · intro h ⟨p, hp1, hp2, hp⟩
    have := h ⟨p, hp1, hp2, by omega⟩; omega
  · intro h ⟨p, hp1, hp2, hp⟩
    have := h ⟨p, hp1, hp2, by omega⟩; omega

theorem legalW_swap {N : ℕ} (hd : d ∈ deals N) (i j : ℤ) :
    LegalW N d i j ↔ LegalM N (d.map not) j i := by
  unfold LegalM LegalW
  simp only [A_map_not hd]
  constructor
  · intro h ⟨p, hp1, hp2, hp⟩
    have := h ⟨p, hp1, hp2, by omega⟩; omega
  · intro h ⟨p, hp1, hp2, hp⟩
    have := h ⟨p, hp1, hp2, by omega⟩; omega

theorem normReplyE_swap {N : ℕ} (hd : d ∈ deals N) (i j : ℤ) :
    NormReplyE N d i j ↔ NormReplyW N (d.map not) j i := by
  unfold NormReplyE NormReplyW
  simp only [A_map_not hd]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun ⟨p, hp1, hp2, hp⟩ => ?_, fun h => ?_⟩
    · obtain ⟨a, b⟩ := h1 ⟨p, hp1, hp2, by omega⟩
      exact ⟨by omega, fun q hq1 hq2 hq => b q hq1 hq2 (by omega)⟩
    · exact h2 (fun q hq1 hq2 => by have := h q hq1 hq2; omega)
  · rintro ⟨h1, h2⟩
    refine ⟨fun ⟨p, hp1, hp2, hp⟩ => ?_, fun h => ?_⟩
    · obtain ⟨a, b⟩ := h1 ⟨p, hp1, hp2, by omega⟩
      exact ⟨by omega, fun q hq1 hq2 hq => b q hq1 hq2 (by omega)⟩
    · exact h2 (fun q hq1 hq2 => by have := h q hq1 hq2; omega)

theorem normReplyW_swap {N : ℕ} (hd : d ∈ deals N) (i j : ℤ) :
    NormReplyW N d i j ↔ NormReplyE N (d.map not) j i := by
  unfold NormReplyE NormReplyW
  simp only [A_map_not hd]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun ⟨p, hp1, hp2, hp⟩ => ?_, fun h => ?_⟩
    · obtain ⟨a, b⟩ := h1 ⟨p, hp1, hp2, by omega⟩
      exact ⟨by omega, fun q hq1 hq2 hq => b q hq1 hq2 (by omega)⟩
    · exact h2 (fun q hq1 hq2 => by have := h q hq1 hq2; omega)
  · rintro ⟨h1, h2⟩
    refine ⟨fun ⟨p, hp1, hp2, hp⟩ => ?_, fun h => ?_⟩
    · obtain ⟨a, b⟩ := h1 ⟨p, hp1, hp2, by omega⟩
      exact ⟨by omega, fun q hq1 hq2 hq => b q hq1 hq2 (by omega)⟩
    · exact h2 (fun q hq1 hq2 => by have := h q hq1 hq2; omega)

/-- Complement of an outcome among the first `N` tricks. -/
def cmpl (N : ℕ) (y : Finset ℕ) : Finset ℕ := Finset.Icc 1 N \ y

theorem cmpl_win {n : ℕ} {y : Finset ℕ} (hy : y ⊆ Finset.Icc 1 n) :
    cmpl (n + 1) (insert 1 (shiftOut y)) = shiftOut (cmpl n y) := by
  ext t
  simp only [cmpl, shiftOut, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_image, not_or, not_exists, not_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨t - 1, ⟨⟨by omega, by omega⟩, fun h => h4 (t - 1) h (by omega)⟩, by omega⟩
  · rintro ⟨a, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, by omega, fun b hb hb' => h3 (by
      have : b = a := by omega
      rw [← this]; exact hb)⟩

theorem cmpl_lose {n : ℕ} {y : Finset ℕ} (hy : y ⊆ Finset.Icc 1 n) :
    cmpl (n + 1) (shiftOut y) = insert 1 (shiftOut (cmpl n y)) := by
  ext t
  simp only [cmpl, shiftOut, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_image, not_exists, not_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases ht : t = 1
    · exact Or.inl ht
    · right
      refine ⟨t - 1, ⟨⟨by omega, by omega⟩, fun h => h3 (t - 1) h (by omega)⟩, by omega⟩
  · rintro (rfl | ⟨a, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
    · exact ⟨⟨le_rfl, by omega⟩, fun a ha h => by
        have := Finset.mem_Icc.1 (hy ha); omega⟩
    · exact ⟨⟨by omega, by omega⟩, fun b hb hb' => h3 (by
        have : b = a := by omega
        rw [← this]; exact hb)⟩

/-- Swapping the hands turns a play of `(nW, nE)` into a play of `(nE, nW)` with the roles of
the leader exchanged and the set of tricks West won complemented. -/
theorem Reach_swap : ∀ (nW nE : Bool) (N : ℕ) (d : List Bool) (lead : Bool) (y : Finset ℕ),
    d ∈ deals N → Reach nW nE N d lead y →
    Reach nE nW N (d.map not) (!lead) (cmpl N y)
  | _, _, 0, d, lead, y, hd, h => by
    rw [Reach.eq_1] at h; subst h; rw [Reach.eq_1]; simp [cmpl]
  | nW, nE, n + 1, d, true, y, hd, h => by
    rw [Reach.eq_2] at h
    obtain ⟨i, j, hi1, hi2, hj1, hj2, hnl, hlm, hnr, h⟩ := h
    rw [Bool.not_true, Reach.eq_3]
    refine ⟨j, i, hj1, hj2, hi1, hi2, fun h => ?_, ?_, fun h => ?_, ?_⟩
    · exact (normLeadW_swap hd i).1 (hnl h)
    · exact (legalM_swap hd i j).1 hlm
    · exact (normReplyE_swap hd i j).1 (hnr h)
    · have hA : A (n + 1) (d.map not) j i = -A (n + 1) d i j := A_map_not hd j i
      have hdel := (isDel_sub hd hi1 hi2 hj1 hj2).mem'
      rw [sub_map_not]
      by_cases hw : A (n + 1) d i j = 1
      · rw [ite_eq_left hw] at h
        obtain ⟨y', hy', rfl⟩ := h
        rw [ite_eq_right (by omega), cmpl_win (Reach_subset _ _ _ _ _ _ hy')]
        exact ⟨_, Reach_swap _ _ n _ _ _ hdel hy', rfl⟩
      · rw [ite_eq_right hw] at h
        obtain ⟨y', hy', rfl⟩ := h
        have : A (n + 1) d i j = -1 := by
          rcases A_pm hd hi1 hi2 hj1 hj2 with h' | h'
          · exact absurd h' hw
          · exact h'
        rw [ite_eq_left (by omega), cmpl_lose (Reach_subset _ _ _ _ _ _ hy')]
        exact ⟨_, Reach_swap _ _ n _ _ _ hdel hy', rfl⟩
  | nW, nE, n + 1, d, false, y, hd, h => by
    rw [Reach.eq_3] at h
    obtain ⟨i, j, hi1, hi2, hj1, hj2, hnl, hlm, hnr, h⟩ := h
    rw [Bool.not_false, Reach.eq_2]
    refine ⟨j, i, hj1, hj2, hi1, hi2, fun h => ?_, ?_, fun h => ?_, ?_⟩
    · exact (normLeadE_swap hd j).1 (hnl h)
    · exact (legalW_swap hd i j).1 hlm
    · exact (normReplyW_swap hd i j).1 (hnr h)
    · have hA : A (n + 1) (d.map not) j i = -A (n + 1) d i j := A_map_not hd j i
      have hdel := (isDel_sub hd hi1 hi2 hj1 hj2).mem'
      rw [sub_map_not]
      by_cases hw : A (n + 1) d i j = 1
      · rw [ite_eq_left hw] at h
        obtain ⟨y', hy', rfl⟩ := h
        rw [ite_eq_right (by omega), cmpl_win (Reach_subset _ _ _ _ _ _ hy')]
        exact ⟨_, Reach_swap _ _ n _ _ _ hdel hy', rfl⟩
      · rw [ite_eq_right hw] at h
        obtain ⟨y', hy', rfl⟩ := h
        have : A (n + 1) d i j = -1 := by
          rcases A_pm hd hi1 hi2 hj1 hj2 with h' | h'
          · exact absurd h' hw
          · exact h'
        rw [ite_eq_left (by omega), cmpl_lose (Reach_subset _ _ _ _ _ _ hy')]
        exact ⟨_, Reach_swap _ _ n _ _ _ hdel hy', rfl⟩

/-! ### Counting criterion for the order of `L_N` -/

theorem sig_cmpl {N m : ℕ} {y : Finset ℕ} (hy : y ⊆ Finset.Icc 1 N) (hm : m ≤ N) :
    sig N m (cmpl N y) = -sig N m y := by
  unfold sig cmpl
  have hF : (Finset.Icc 1 N).filter (fun t => N - m < t) = Finset.Icc (N - m + 1) N := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have e : ((Finset.Icc 1 N \ y).filter (fun t => N - m < t)) =
      (Finset.Icc 1 N).filter (fun t => N - m < t) \ y.filter (fun t => N - m < t) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hsub : y.filter (fun t => N - m < t) ⊆ (Finset.Icc 1 N).filter (fun t => N - m < t) :=
    Finset.filter_subset_filter _ hy
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  have h3 : ((Finset.Icc 1 N).filter (fun t => N - m < t)).card = m := by
    rw [hF, Nat.card_Icc]; omega
  rw [e]
  omega

theorem descList_pairwise (x : Finset ℕ) : (descList x).Pairwise (· > ·) := by
  unfold descList
  rw [List.pairwise_reverse]
  exact List.Pairwise.imp (fun h => h) (List.Pairwise.filter _ List.pairwise_lt_range)

theorem mem_descList (x : Finset ℕ) (t : ℕ) : t ∈ descList x ↔ t ∈ x := by
  unfold descList
  simp only [List.mem_reverse, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) h), h⟩

theorem descList_nodup (x : Finset ℕ) : (descList x).Nodup :=
  (descList_pairwise x).imp (fun h => ne_of_gt h)

theorem len_filter_desc (x : Finset ℕ) (a : ℕ) :
    ((descList x).filter (fun t => decide (a ≤ t))).length = (x.filter (fun t => a ≤ t)).card := by
  rw [← List.toFinset_card_of_nodup ((descList_nodup x).filter _)]
  congr 1
  ext t
  simp only [List.mem_toFinset, List.mem_filter, mem_descList, Finset.mem_filter,
    decide_eq_true_eq]

theorem dec_filter : ∀ (L : List ℕ), L.Pairwise (· > ·) → ∀ (a i : ℕ),
    (i < (L.filter (fun t => decide (a ≤ t))).length ↔ ∃ h : i < L.length, a ≤ L[i])
  | [], _, a, i => by simp
  | b :: L, hL, a, i => by
    have hL' := List.pairwise_cons.1 hL
    by_cases hab : a ≤ b
    · rw [List.filter_cons_of_pos (by simpa using hab)]
      cases i with
      | zero => simp [hab]
      | succ i =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]
        exact dec_filter L hL'.2 a i
    · have hnone : L.filter (fun t => decide (a ≤ t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht; have := hL'.1 t ht; simp; omega
      rw [List.filter_cons_of_neg (by simpa using hab), hnone]
      simp only [List.length_nil, Nat.not_lt_zero, false_iff, not_exists]
      intro h
      cases i with
      | zero => simpa using hab
      | succ i =>
        have hi : i < L.length := by simpa using h
        have h1 := hL'.1 (L[i]) (List.getElem_mem hi)
        simp only [List.getElem_cons_succ]
        omega

theorem LnLE_of_counts {N : ℕ} {x y : Finset ℕ} (hx : x ⊆ Finset.Icc 1 N)
    (hy : y ⊆ Finset.Icc 1 N)
    (h : ∀ s : ℕ, (x.filter (fun t => s < t)).card ≤ (y.filter (fun t => s < t)).card) :
    LnLE x y := by
  have hc : x.card ≤ y.card := by
    have := h 0
    rwa [Finset.filter_true_of_mem (fun t ht => by have := Finset.mem_Icc.1 (hx ht); omega),
      Finset.filter_true_of_mem (fun t ht => by have := Finset.mem_Icc.1 (hy ht); omega)] at this
  refine ⟨hc, ?_⟩
  have hlx : (descList x).length = x.card := by
    rw [← List.toFinset_card_of_nodup (descList_nodup x)]
    congr 1; ext t; simp [mem_descList]
  have hly : (descList y).length = y.card := by
    rw [← List.toFinset_card_of_nodup (descList_nodup y)]
    congr 1; ext t; simp [mem_descList]
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hlx, hly]; omega, fun i h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_take]
  have hi : i < (descList x).length := h1
  set a := (descList x)[i] with ha
  have hax : a ∈ x := (mem_descList x a).1 (List.getElem_mem _)
  have ha1 : 1 ≤ a := (Finset.mem_Icc.1 (hx hax)).1
  have c1 : i < ((descList x).filter (fun t => decide (a ≤ t))).length :=
    (dec_filter _ (descList_pairwise x) a i).2 ⟨hi, le_rfl⟩
  rw [len_filter_desc] at c1
  have c2 := h (a - 1)
  have e1 : (x.filter (fun t => a ≤ t)) = x.filter (fun t => a - 1 < t) := by
    apply Finset.filter_congr; intro t _; omega
  have e2 : (y.filter (fun t => a ≤ t)) = y.filter (fun t => a - 1 < t) := by
    apply Finset.filter_congr; intro t _; omega
  rw [← e1] at c2
  rw [← e2] at c2
  have c3 : i < ((descList y).filter (fun t => decide (a ≤ t))).length := by
    rw [len_filter_desc]; omega
  obtain ⟨hh, hh2⟩ := (dec_filter _ (descList_pairwise y) a i).1 c3
  exact hh2

/-! ### Proof of the saddle point -/

theorem dichL {N : ℕ} (hd : d ∈ deals N) (lead : Bool) (m : ℕ) (hm : m ≤ N) (u : ℤ)
    (hp : (u - m) % 2 = 0) (h : ¬ ReqL N d lead m u) : ReqL N (d.map not) (!lead) m (2 - u) := by
  cases lead
  · exact dichE hd m hm u hp h
  · exact dichW hd m hm u hp h

theorem Reach_exists : ∀ (N : ℕ) (d : List Bool) (lead : Bool), d ∈ deals N →
    ∃ y, Reach true true N d lead y
  | 0, _, _, _ => ⟨∅, by rw [Reach.eq_1]⟩
  | n + 1, d, true, hd => by
    obtain ⟨i, hi1, hi2, hnl⟩ := ex_NormLeadW hd (by omega : 1 ≤ n + 1)
    obtain ⟨j, hj1, hj2, hnr, hlm⟩ := ex_NormReplyE hd hi1 hi2
    have hdel := (isDel_sub hd hi1 hi2 hj1 hj2).mem'
    by_cases hA : A (n + 1) d i j = 1
    · obtain ⟨y', hy'⟩ := Reach_exists n (sub d i j) true hdel
      refine ⟨insert 1 (shiftOut y'), ?_⟩
      rw [Reach.eq_2]
      exact ⟨i, j, hi1, hi2, hj1, hj2, fun _ => hnl, hlm, fun _ => hnr,
        by rw [ite_eq_left hA]; exact ⟨y', hy', rfl⟩⟩
    · obtain ⟨y', hy'⟩ := Reach_exists n (sub d i j) false hdel
      refine ⟨shiftOut y', ?_⟩
      rw [Reach.eq_2]
      exact ⟨i, j, hi1, hi2, hj1, hj2, fun _ => hnl, hlm, fun _ => hnr,
        by rw [ite_eq_right hA]; exact ⟨y', hy', rfl⟩⟩
  | n + 1, d, false, hd => by
    obtain ⟨j, hj1, hj2, hnl⟩ := ex_NormLeadE hd (by omega : 1 ≤ n + 1)
    obtain ⟨i, hi1, hi2, hnr, hl⟩ := ex_NormReplyW hd hj1 hj2
    have hdel := (isDel_sub hd hi1 hi2 hj1 hj2).mem'
    by_cases hA : A (n + 1) d i j = 1
    · obtain ⟨y', hy'⟩ := Reach_exists n (sub d i j) true hdel
      refine ⟨insert 1 (shiftOut y'), ?_⟩
      rw [Reach.eq_3]
      exact ⟨i, j, hi1, hi2, hj1, hj2, fun _ => hnl, hl, fun _ => hnr,
        by rw [ite_eq_left hA]; exact ⟨y', hy', rfl⟩⟩
    · obtain ⟨y', hy'⟩ := Reach_exists n (sub d i j) false hdel
      refine ⟨shiftOut y', ?_⟩
      rw [Reach.eq_3]
      exact ⟨i, j, hi1, hi2, hj1, hj2, fun _ => hnl, hl, fun _ => hnr,
        by rw [ite_eq_right hA]; exact ⟨y', hy', rfl⟩⟩

theorem Reach_mono_E : ∀ (N : ℕ) (d : List Bool) (lead : Bool) (y : Finset ℕ),
    Reach true true N d lead y → Reach true false N d lead y
  | 0, _, _, _, h => h
  | n + 1, d, true, y, h => by
    rw [Reach.eq_2] at h ⊢
    obtain ⟨i, j, hi1, hi2, hj1, hj2, hnl, hlm, hnr, h⟩ := h
    refine ⟨i, j, hi1, hi2, hj1, hj2, hnl, hlm, fun h => absurd h (by simp), ?_⟩
    by_cases hA : A (n + 1) d i j = 1
    · rw [ite_eq_left hA] at h ⊢
      obtain ⟨y', hy', rfl⟩ := h
      exact ⟨y', Reach_mono_E n _ _ _ hy', rfl⟩
    · rw [ite_eq_right hA] at h ⊢
      obtain ⟨y', hy', rfl⟩ := h
      exact ⟨y', Reach_mono_E n _ _ _ hy', rfl⟩
  | n + 1, d, false, y, h => by
    rw [Reach.eq_3] at h ⊢
    obtain ⟨i, j, hi1, hi2, hj1, hj2, hnl, hlm, hnr, h⟩ := h
    refine ⟨i, j, hi1, hi2, hj1, hj2, fun h => absurd h (by simp), hlm, hnr, ?_⟩
    by_cases hA : A (n + 1) d i j = 1
    · rw [ite_eq_left hA] at h ⊢
      obtain ⟨y', hy', rfl⟩ := h
      exact ⟨y', Reach_mono_E n _ _ _ hy', rfl⟩
    · rw [ite_eq_right hA] at h ⊢
      obtain ⟨y', hy', rfl⟩ := h
      exact ⟨y', Reach_mono_E n _ _ _ hy', rfl⟩

theorem Reach_mono_W : ∀ (N : ℕ) (d : List Bool) (lead : Bool) (y : Finset ℕ),
    Reach true true N d lead y → Reach false true N d lead y
  | 0, _, _, _, h => h
  | n + 1, d, true, y, h => by
    rw [Reach.eq_2] at h ⊢
    obtain ⟨i, j, hi1, hi2, hj1, hj2, hnl, hlm, hnr, h⟩ := h
    refine ⟨i, j, hi1, hi2, hj1, hj2, fun h => absurd h (by simp), hlm, hnr, ?_⟩
    by_cases hA : A (n + 1) d i j = 1
    · rw [ite_eq_left hA] at h ⊢
      obtain ⟨y', hy', rfl⟩ := h
      exact ⟨y', Reach_mono_W n _ _ _ hy', rfl⟩
    · rw [ite_eq_right hA] at h ⊢
      obtain ⟨y', hy', rfl⟩ := h
      exact ⟨y', Reach_mono_W n _ _ _ hy', rfl⟩
  | n + 1, d, false, y, h => by
    rw [Reach.eq_3] at h ⊢
    obtain ⟨i, j, hi1, hi2, hj1, hj2, hnl, hlm, hnr, h⟩ := h
    refine ⟨i, j, hi1, hi2, hj1, hj2, hnl, hlm, fun h => absurd h (by simp), ?_⟩
    by_cases hA : A (n + 1) d i j = 1
    · rw [ite_eq_left hA] at h ⊢
      obtain ⟨y', hy', rfl⟩ := h
      exact ⟨y', Reach_mono_W n _ _ _ hy', rfl⟩
    · rw [ite_eq_right hA] at h ⊢
      obtain ⟨y', hy', rfl⟩ := h
      exact ⟨y', Reach_mono_W n _ _ _ hy', rfl⟩

theorem sig_par (N m : ℕ) (y : Finset ℕ) : (sig N m y - m) % 2 = 0 := by
  unfold sig; omega

theorem sig_eq_count {N s : ℕ} (hs : s ≤ N) (y : Finset ℕ) :
    sig N (N - s) y = 2 * ((y.filter (fun t => s < t)).card : ℤ) - ((N - s : ℕ) : ℤ) := by
  unfold sig
  have : N - (N - s) = s := by omega
  rw [this]

/-- **Saddle point** (the content of Theorem 7.1, in terms of the lattice `L_N`). From every
position there is an outcome `Ω` (the outcome of mutual normal play) such that, if West follows
the normal strategy, every outcome is `≥ Ω` in `L_N`, and if East follows the normal strategy,
every outcome is `≤ Ω`. Checked by brute force for all deals with `N ≤ 6` (both players on lead,
all tie-breaks in the normal lead). -/
theorem saddle (hd : d ∈ deals N) (lead : Bool) :
    ∃ Ω : Finset ℕ, Ω ⊆ Finset.Icc 1 N ∧ (∀ y, Reach true false N d lead y → LnLE Ω y) ∧
      (∀ y, Reach false true N d lead y → LnLE y Ω) := by
  obtain ⟨Ω, hΩ⟩ := Reach_exists N d lead hd
  have hΩs := Reach_subset _ _ _ _ _ _ hΩ
  have hWf : Reach true false N d lead Ω := Reach_mono_E _ _ _ _ hΩ
  have hfE : Reach false true N d lead Ω := Reach_mono_W _ _ _ _ hΩ
  have hbar : d.map not ∈ deals N := map_not_mem_deals hd
  have hA : ∀ m, m ≤ N → ∀ y, Reach true false N d lead y → sig N m Ω ≤ sig N m y := by
    intro m hm y hy
    have hp := sig_par N m Ω
    have hReq : ReqL N d lead m (sig N m Ω) := by
      by_contra hn
      have h1 := dichL hd lead m hm _ hp hn
      have h2 := famW N (d.map not) (!lead) (cmpl N Ω) hbar
        (Reach_swap _ _ _ _ _ _ hd hfE) m hm (2 - sig N m Ω) (by omega) h1
      rw [sig_cmpl hΩs hm] at h2
      omega
    exact famW N d lead y hd hy m hm _ hp hReq
  have hB : ∀ m, m ≤ N → ∀ y, Reach false true N d lead y → sig N m y ≤ sig N m Ω := by
    intro m hm y hy
    have hp := sig_par N m Ω
    have hys := Reach_subset _ _ _ _ _ _ hy
    by_cases hR : ReqL N d lead m (sig N m Ω + 2)
    · have := famW N d lead Ω hd hWf m hm _ (by omega) hR
      omega
    · have h1 := dichL hd lead m hm _ (by omega) hR
      have h2 := famW N (d.map not) (!lead) (cmpl N y) hbar
        (Reach_swap _ _ _ _ _ _ hd hy) m hm (2 - (sig N m Ω + 2)) (by omega) h1
      rw [sig_cmpl hys hm] at h2
      omega
  refine ⟨Ω, hΩs, fun y hy => ?_, fun y hy => ?_⟩
  · refine LnLE_of_counts hΩs (Reach_subset _ _ _ _ _ _ hy) fun s => ?_
    by_cases hs : s ≤ N
    · have := hA (N - s) (by omega) y hy
      rw [sig_eq_count hs, sig_eq_count hs] at this
      omega
    · rw [Finset.filter_false_of_mem (fun t ht => by have := Finset.mem_Icc.1 (hΩs ht); omega)]
      simp
  · refine LnLE_of_counts (Reach_subset _ _ _ _ _ _ hy) hΩs fun s => ?_
    by_cases hs : s ≤ N
    · have := hB (N - s) (by omega) y hy
      rw [sig_eq_count hs, sig_eq_count hs] at this
      omega
    · rw [Finset.filter_false_of_mem (fun t ht => by
        have := Finset.mem_Icc.1 ((Reach_subset _ _ _ _ _ _ hy) ht); omega)]
      simp

/-- **Theorem 7.1** (p. 11). *The normal strategy is optimal in Generalized Greedy Whist.*
West's score is `φ(x)` where `x` is the set of tricks West wins and `φ` is order preserving on
`L_N`; West maximises, East minimises.

Optimality is stated as: for every threshold `c`, if West can guarantee a score `≥ c` at all
(`Force false false`), then he can do so with the normal strategy (`Force true false`); and
if West can guarantee `≥ c` against East's normal strategy (`Force false true`) he can against
every East strategy, i.e. East loses nothing by playing normally. -/
theorem theorem_7_1 (hd : d ∈ deals N) (lead : Bool) (φ : Finset ℕ → ℤ)
    (hφ : ∀ x y : Finset ℕ, x ⊆ Finset.Icc 1 N → y ⊆ Finset.Icc 1 N → LnLE x y → φ x ≤ φ y)
    (c : ℤ) :
    (Force false false N d lead (fun y => c ≤ φ y) ↔ Force true false N d lead (fun y => c ≤ φ y)) ∧
    (Force false false N d lead (fun y => c ≤ φ y) ↔ Force false true N d lead (fun y => c ≤ φ y)) := by
  have hard : Force false true N d lead (fun y => c ≤ φ y) →
      Force true false N d lead (fun y => c ≤ φ y) := by
    intro h
    obtain ⟨y0, hy0, hP⟩ := Force_extract N d lead _ hd h
    obtain ⟨Ω, hΩ, hW, hE⟩ := saddle hd lead
    have hc : c ≤ φ Ω := le_trans hP (hφ _ _ (Reach_subset _ _ _ _ _ _ hy0) hΩ (hE y0 hy0))
    refine Force_of_reach N d lead _ hd (fun y hy => le_trans hc ?_)
    exact hφ _ _ hΩ (Reach_subset _ _ _ _ _ _ hy) (hW y hy)
  have m1 := Force_W_mono N d lead (fun y => c ≤ φ y)
  have m2 := Force_E_mono N d lead (fun y => c ≤ φ y)
  exact ⟨⟨fun h => hard (m2 h), m1⟩, ⟨m2, fun h => m1 (hard h)⟩⟩


/-- Wästlund's example (1), p. 3 (West `K Q`, East `A J`, i.e. cards `J=1, Q=2, K=3, A=4`):
`tr(A) = 0`, so the player on lead wins. -/
example : trace 2 [false, true, true, false] = 0 ∧
    Wins 2 (leaderHand [false, true, true, false]) (followerHand [false, true, true, false]) ∧
    Wins 2 (followerHand [false, true, true, false]) (leaderHand [false, true, true, false]) := by
  have hd : [false, true, true, false] ∈ deals 2 := by decide
  have h0 : trace 2 [false, true, true, false] = 0 := by
    rw [trace_eq_T]; decide +kernel
  have := five_card hd
  exact ⟨h0, this.1.2 (by omega), this.2.2 (by omega)⟩

end Whist.Paper.FiveCard
