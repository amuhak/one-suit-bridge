import Whist.W91.Main

/-!
# Wästlund, Lemma 9.3 and Theorem 9.4 (pp. 19, 29): there is no point in holding up

Reference: J. Wästlund, *A solution of two-person single-suit whist*, Electron. J. Combin. 12
(2005), #R43.

West leads the card `W_i` (in the deal `d` of size `n + 1`) and East, the follower, minimises
West's payoff. `payV n d i j` (`Whist/W91/Game.lean`) is West's actual game value when the first
trick is `W_i` against `E_j`. East "takes the trick as cheaply as possible" with `E_{j₀}`, where
`j₀` is the least `j` with `A i j = −1` (i.e. `E_j > W_i`). Every other reply `j` is either a
more expensive winner or a hold-up (`E_j < W_i`). The theorems say `j₀` is optimal for East:
`payV n d i j₀ ≤ payV n d i j` for every `j`.

By the colour symmetry (`payD_map_not`, `leaderHand_map_not`) the same holds with the roles of
West and East exchanged.

Proof. By `W91.value` both payoffs are `payD`, i.e. functions of `H` of the two remaining deals.
Those deals are *sandwiched* (`Sand`): their row profiles satisfy `C₁ ≤ C₀ ≤ C₁ + 1`. For such a
pair the needed inequality `F n (H D₁) + F n (−H D₀) ≥ −2` follows from the bars `H̲, H̄` except in
one configuration, which is excluded by comparing conditions E1–E3 / W1–W3 of the two deals
(`Sand.noCfg_E`, `Sand.noCfg_W`). If East's cheapest winner is the ace, Lemma 9.3 is handled
directly (`hold_up_core_ace`).
-/

namespace Whist
namespace Paper
namespace HoldUp

open W91

/-! ## List-level helpers (copied from `Whist/W91/Game.lean`, where they are private) -/

private theorem getD_eq' {l : List Nat} {k : Nat} (h : k < l.length) : l.getD k 0 = l[k] := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem getD_inj {l : List Nat} (hl : l.Nodup) {a b : Nat} (ha : a < l.length)
    (hb : b < l.length) (h : l.getD a 0 = l.getD b 0) : a = b := by
  rw [getD_eq' ha, getD_eq' hb] at h
  exact (List.Nodup.getElem_inj_iff hl).1 h

private theorem eCard_inj {n : Nat} {d : List Bool} (hd : d ∈ deals n) {i i' : Int} (h1 : 1 ≤ i)
    (h2 : i ≤ n) (h1' : 1 ≤ i') (h2' : i' ≤ n) (h : eCard d i = eCard d i') : i = i' := by
  have hg := (good_of_mem_deals hd).1
  have hl := length_followerHand hd
  have := getD_inj hg.nodupR (a := (i - 1).toNat) (b := (i' - 1).toNat) (by omega) (by omega) h
  omega

private theorem pay_eq_payV' {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1)) {i j : Int}
    (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) :
    pay n (leaderHand d) (followerHand d) (wCard d i) (eCard d j) = payV n d i j := by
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
  have m1 := V_map (n := n) (shift (wCard d i) (eCard d j)) (L := (leaderHand d).erase (wCard d i))
    (R := (followerHand d).erase (eCard d j)) (fun x hx y hy hxy =>
      shift_lt hab (rest x hx).1 (rest x hx).2 (rest y hy).1 (rest y hy).2 hxy)
  have m2 := V_map (n := n) (shift (wCard d i) (eCard d j)) (L := (followerHand d).erase (eCard d j))
    (R := (leaderHand d).erase (wCard d i)) (fun x hx y hy hxy =>
      shift_lt hab (rest x hx.symm).1 (rest x hx.symm).2 (rest y hy.symm).1
        (rest y hy.symm).2 hxy)
  unfold pay payV sub
  rw [hLq, hRq, m1, m2]
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · rw [ite_eq_right (by omega), ite_eq_right (by rw [A_eq_neg_one hi1 hi2 hj1 hj2 h]; omega)]
  · rw [ite_eq_left h, ite_eq_left (A_eq_one hi1 hi2 hj1 hj2 h)]

private theorem lt_of_A_eq_one {n : Nat} {d : List Bool} (hd : d ∈ deals n) {i j : Int}
    (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n) (h : A n d i j = 1) :
    eCard d j < wCard d i := by
  by_contra hc
  have hne := wCard_ne_eCard hd hi1 hi2 hj1 hj2
  rw [A_eq_neg_one hi1 hi2 hj1 hj2 (by omega)] at h
  omega

private theorem lt_of_A_eq_neg_one {n : Nat} {d : List Bool} (hd : d ∈ deals n) {i j : Int}
    (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n) (h : A n d i j = -1) :
    wCard d i < eCard d j := by
  by_contra hc
  have hne := wCard_ne_eCard hd hi1 hi2 hj1 hj2
  rw [A_eq_one hi1 hi2 hj1 hj2 (by omega)] at h
  omega

/-! ## All of one side high; one high card -/

/-- If every card of `L` beats every card of `R`, the leader holding `L` wins all `n` tricks. -/
private theorem V_allHigh : ∀ {n : Nat} {L R : List Nat}, Good n L R →
    (∀ x ∈ L, ∀ y ∈ R, y < x) → V n L R = n ∧ V n R L = -(n : Int)
  | 0, L, R, _, _ => by simp [V]
  | n + 1, L, R, h, hh => by
    have key : ∀ a ∈ L, ∀ b ∈ R,
        V n (L.erase a) (R.erase b) = n ∧ V n (R.erase b) (L.erase a) = -(n : Int) :=
      fun a ha b hb => V_allHigh (h.erase ha hb)
        (fun x hx y hy => hh x (List.mem_of_mem_erase hx) y (List.mem_of_mem_erase hy))
    constructor
    · rw [V_succ]
      obtain ⟨a, ha, ea⟩ := maxOver_mem
        (f := fun a => minOver (fun b => pay n L R a b) R) h.ne_nil_left
      rw [ea]
      obtain ⟨b, hb, eb⟩ := minOver_mem (f := fun b => pay n L R a b) h.ne_nil_right
      rw [eb]
      unfold pay
      rw [ite_eq_left (hh a ha b hb), (key a ha b hb).1]
      push_cast; ring
    · rw [V_succ]
      obtain ⟨b, hb, eb⟩ := maxOver_mem
        (f := fun b => minOver (fun a => pay n R L b a) L) h.ne_nil_right
      rw [eb]
      obtain ⟨a, ha, ea⟩ := minOver_mem (f := fun a => pay n R L b a) h.ne_nil_left
      rw [ea]
      unfold pay
      rw [ite_eq_right (by have := hh a ha b hb; omega), (key a ha b hb).1]
      push_cast; ring

/-- `R` has one card `t` above all of `L`; all its other cards are below all of `L`.
Then the leader holding `L` still takes at least `n − 1` of the `n` tricks (net `n − 2`). -/
private theorem V_oneHigh : ∀ {n : Nat} {L R : List Nat} {t : Nat}, Good (n + 1) L R → t ∈ R →
    (∀ x ∈ L, x < t) → (∀ y ∈ R, y ≠ t → ∀ x ∈ L, y < x) → (n : Int) + 1 - 2 ≤ V (n + 1) L R
  | 0, L, R, t, h, _, _, _ => by
    rw [V_succ]
    obtain ⟨a, ha, ea⟩ := maxOver_mem
      (f := fun a => minOver (fun b => pay 0 L R a b) R) h.ne_nil_left
    rw [ea]
    obtain ⟨b, hb, eb⟩ := minOver_mem (f := fun b => pay 0 L R a b) h.ne_nil_right
    rw [eb]
    unfold pay
    split_ifs <;> simp [V]
  | n + 1, L, R, t, h, ht, htop, hdead => by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h.ne_nil_left
    rw [V_succ]
    refine le_trans ?_ (le_maxOver (f := fun a => minOver (fun b => pay (n + 1) L R a b) R) ha)
    obtain ⟨b, hb, eb⟩ := minOver_mem (f := fun b => pay (n + 1) L R a b) h.ne_nil_right
    rw [eb]
    unfold pay
    by_cases hbt : b = t
    · subst hbt
      have h1 : ¬ (a > b) := by have := htop a ha; omega
      rw [ite_eq_right h1]
      have := (V_allHigh (h.erase ha hb) (fun x hx y hy =>
        hdead y (List.mem_of_mem_erase hy) ((h.nodupR.mem_erase_iff.1 hy).1) x
          (List.mem_of_mem_erase hx))).2
      rw [this]; push_cast; omega
    · have h1 : a > b := hdead b hb hbt a ha
      rw [ite_eq_left h1]
      have := V_oneHigh (h.erase ha hb) ((List.mem_erase_of_ne (Ne.symm hbt)).2 ht)
        (fun x hx => htop x (List.mem_of_mem_erase hx))
        (fun y hy hyt x hx => hdead y (List.mem_of_mem_erase hy) hyt x (List.mem_of_mem_erase hx))
      push_cast; omega

/-- **Hold-up core (ace case, `a` is West's lowest card).** East's cheapest winner `b₀` is the
ace; all East's other cards are below all West's cards. -/
theorem hold_up_core_ace {n : Nat} {L R : List Nat} {a b' b₀ : Nat} (h : Good (n + 1) L R)
    (ha : a ∈ L) (hamin : ∀ x ∈ L, a ≤ x) (hb' : b' ∈ R) (hb₀ : b₀ ∈ R) (hne : b' ≠ b₀)
    (htop : ∀ x ∈ L, x < b₀) (hdead : ∀ c ∈ R, c ≠ b₀ → c < a) :
    -2 ≤ V n (L.erase a) (R.erase b') + V n (R.erase b₀) (L.erase a) := by
  cases n with
  | zero => simp [V]
  | succ m =>
    have hlow : ∀ y ∈ R.erase b₀, ∀ x ∈ L.erase a, y < x := fun y hy x hx =>
      lt_of_lt_of_le (hdead y (List.mem_of_mem_erase hy) ((h.nodupR.mem_erase_iff.1 hy).1))
        (hamin x (List.mem_of_mem_erase hx))
    have e2 := (V_allHigh (h.erase ha hb₀) (fun x hx y hy => hlow y hy x hx)).2
    have e1 := V_oneHigh (h.erase ha hb') ((List.mem_erase_of_ne (Ne.symm hne)).2 hb₀)
      (fun x hx => htop x (List.mem_of_mem_erase hx))
      (fun y hy hyt x hx => lt_of_lt_of_le (hdead y (List.mem_of_mem_erase hy) hyt)
        (hamin x (List.mem_of_mem_erase hx)))
    omega

section Sandwich

/-! ## Sandwiched pairs of deals -/

/-- Two deals of the same size whose row profiles satisfy `C₁ ≤ C₀ ≤ C₁ + 1`
(`D₁` is `D₀` with West's cards weakened slightly), with the same ace owner. -/
structure Sand (n : Nat) (D0 D1 : List Bool) (C0 C1 : Int → Int) : Prop where
  m0 : D0 ∈ deals n
  m1 : D1 ∈ deals n
  p0 : P82.Prof n D0 C0
  p1 : P82.Prof n D1 C1
  le : ∀ p : Int, 1 ≤ p → p ≤ n → C1 p ≤ C0 p
  ge : ∀ p : Int, 1 ≤ p → p ≤ n → C0 p ≤ C1 p + 1
  ace : eastAce n D0 = eastAce n D1

variable {n : Nat} {D0 D1 : List Bool} {C0 C1 : Int → Int}

theorem Sand.A_le (h : Sand n D0 D1 C0 C1) {p q : Int} (hp1 : 1 ≤ p) (hp2 : p ≤ n) (hq1 : 1 ≤ q)
    (hq2 : q ≤ n) : A n D1 p q ≤ A n D0 p q := by
  obtain ⟨-, -, h0⟩ := h.p0 p hp1 hp2
  obtain ⟨-, -, h1⟩ := h.p1 p hp1 hp2
  have := h.le p hp1 hp2
  have e0 := h0 q hq1 hq2
  have e1 := h1 q hq1 hq2
  have key : A n D1 p q = 1 → A n D0 p q = 1 := fun hh => e0.2 (by have := e1.1 hh; omega)
  rcases A_pm h.m0 hp1 hp2 hq1 hq2 with a | a <;> rcases A_pm h.m1 hp1 hp2 hq1 hq2 with b | b
  · omega
  · omega
  · have := key b; omega
  · omega

theorem Sand.A_ge (h : Sand n D0 D1 C0 C1) {p q : Int} (hp1 : 1 ≤ p) (hp2 : p ≤ n) (hq1 : 1 ≤ q)
    (hq2 : q + 1 ≤ n) : A n D0 p (q + 1) ≤ A n D1 p q := by
  obtain ⟨-, -, h0⟩ := h.p0 p hp1 hp2
  obtain ⟨-, -, h1⟩ := h.p1 p hp1 hp2
  have := h.ge p hp1 hp2
  have e0 := h0 (q + 1) (by omega) hq2
  have e1 := h1 q hq1 (by omega)
  have key : A n D0 p (q + 1) = 1 → A n D1 p q = 1 := fun hh => e1.2 (by have := e0.1 hh; omega)
  rcases A_pm h.m0 hp1 hp2 (show 1 ≤ q + 1 by omega) hq2 with a | a <;>
    rcases A_pm h.m1 hp1 hp2 hq1 (by omega) with b | b
  · omega
  · have := key a; omega
  · omega
  · omega

theorem sumFrom_lt_of {f g : Int → Int} : ∀ {lo : Int} {c : Nat},
    (∀ i, lo ≤ i → i < lo + c → f i ≤ g i) → (∃ i, lo ≤ i ∧ i < lo + c ∧ f i < g i) →
      sumFrom f lo c < sumFrom g lo c
  | _, 0, _, ⟨i, h1, h2, _⟩ => by simp at h2; omega
  | lo, c + 1, h, ⟨i, h1, h2, h3⟩ => by
    simp only [sumFrom]
    have hl := h lo le_rfl (by push_cast; omega)
    by_cases hi : i = lo
    · subst hi
      have := P82.sumFrom_mono (f := f) (g := g) (lo := i + 1) (c := c)
        (fun p hp1 hp2 => h p (by omega) (by push_cast; omega))
      omega
    · have ih := sumFrom_lt_of (f := f) (g := g) (lo := lo + 1) (c := c)
        (fun p hp1 hp2 => h p (by omega) (by push_cast; omega))
        ⟨i, by omega, by push_cast at h2 ⊢; omega, h3⟩
      omega

theorem Sand.T_le (h : Sand n D0 D1 C0 C1) {k : Int} (hk1 : -(n : Int) ≤ k) (hk2 : k ≤ n) :
    T n D1 k ≤ T n D0 k := by
  rw [P82.T_Nc h.m0 h.p0 hk1 hk2, P82.T_Nc h.m1 h.p1 hk1 hk2]
  have := P82.Nc_mono (m := n) (e := fun p => C1 p - p) (e' := fun p => C0 p - p) k
    (fun p hp1 hp2 => by have := h.le p hp1 hp2; omega)
  omega

theorem Sand.T_ge (h : Sand n D0 D1 C0 C1) {k : Int} (hk1 : -(n : Int) ≤ k) (hk2 : k + 1 ≤ n) :
    T n D0 (k + 1) ≤ T n D1 k + 1 := by
  rw [P82.T_Nc h.m0 h.p0 (by omega) hk2, P82.T_Nc h.m1 h.p1 hk1 (by omega)]
  have := P82.Nc_mono (m := n) (e := fun p => C0 p - p - 1) (e' := fun p => C1 p - p) k
    (fun p hp1 hp2 => by have := h.ge p hp1 hp2; omega)
  rw [P82.Nc_shift_neg (fun p => C0 p - p) k] at this
  omega

/-- If some row `p₀` has `c₀ < k + 1` but `c₁ ≥ k`, the bound of `T_ge` improves by `2`. -/
theorem Sand.T_ge_strict (h : Sand n D0 D1 C0 C1) {k : Int} (hk1 : -(n : Int) ≤ k)
    (hk2 : k + 1 ≤ n) {p : Int} (hp1 : 1 ≤ p) (hp2 : p ≤ n) (h0 : C0 p - p < k + 1)
    (h1 : k ≤ C1 p - p) : T n D0 (k + 1) + 1 ≤ T n D1 k := by
  rw [P82.T_Nc h.m0 h.p0 (by omega) hk2, P82.T_Nc h.m1 h.p1 hk1 (by omega)]
  rw [← P82.Nc_shift_neg (fun p => C0 p - p) k]
  have : P82.Nc n (fun p => C0 p - p - 1) k < P82.Nc n (fun p => C1 p - p) k := by
    unfold P82.Nc
    apply sumFrom_lt_of
    · intro i hi1 hi2
      have := h.ge i hi1 (by omega)
      beta_reduce
      split_ifs <;> omega
    · refine ⟨p, hp1, by omega, ?_⟩
      beta_reduce
      split_ifs <;> omega
  omega

/-! ## Bars: the inequality holds unless a very special configuration occurs -/

theorem unsplit_parity {d : List Bool} (hd : d ∈ deals n) (h : Hlo n d = Hhi n d) :
    ((n : Int) + Hlo n d) % 2 = 0 := by
  have hb := Hbars_bounds hd
  by_cases h1 : Hlo n d = n
  · omega
  by_cases h2 : Hlo n d = -(n : Int)
  · omega
  have := T_Hlo_eq_zero hd h (by omega) (by omega)
  have := T_parity hd (k := Hlo n d) (by omega) (by omega)
  omega

theorem Sand.lo_ge (h : Sand n D0 D1 C0 C1) :
    (Hhi n D0 ≠ Hlo n D0 ∧ Hlo n D0 - 1 ≤ Hlo n D1) ∨
      (Hhi n D0 = Hlo n D0 ∧ Hlo n D0 - 2 ≤ Hlo n D1) := by
  have hb1 := Hbars_bounds h.m1
  have hb0 := Hbars_bounds h.m0
  have hl0 := Hlo_le_Hhi h.m0
  by_cases hs : Hlo n D0 = Hhi n D0
  · right
    refine ⟨hs.symm, ?_⟩
    by_cases hc : Hlo n D0 - 2 ≤ -(n : Int)
    · omega
    have hpar := unsplit_parity h.m0 hs
    have hp := T_pos_of_lt_Hlo h.m0 (k := Hlo n D0 - 1) (by omega) (by omega)
    have hq := T_parity h.m0 (k := Hlo n D0 - 1) (by omega) (by omega)
    have hg := h.T_ge (k := Hlo n D0 - 2) (by omega) (by omega)
    have := le_Hlo_of_T_nonneg h.m1 (k := Hlo n D0 - 2) (by omega) (by omega)
      (by rw [show Hlo n D0 - 2 + 1 = Hlo n D0 - 1 by ring] at hg; omega)
    omega
  · left
    refine ⟨fun e => hs e.symm, ?_⟩
    have hsp := Hbars_split h.m0 hs
    by_cases hc : Hlo n D0 - 1 = -(n : Int)
    · omega
    have hg := h.T_ge (k := Hlo n D0 - 1) (by omega) (by omega)
    have := le_Hlo_of_T_nonneg h.m1 (k := Hlo n D0 - 1) (by omega) (by omega)
      (by rw [show Hlo n D0 - 1 + 1 = Hlo n D0 by ring] at hg; omega)
    omega

theorem Sand.bars (h : Sand n D0 D1 C0 C1) :
    (-2 ≤ F n (H n D1) + F n (-(H n D0))) ∨
      (Hhi n D1 = Hlo n D1 + 1 ∧ Hlo n D0 = Hlo n D1 + 1 ∧ Hhi n D0 = Hlo n D0 + 1 ∧
        H n D1 = Hlo n D1 ∧ H n D0 = Hhi n D0 ∧ ((n : Int) + Hlo n D1) % 2 = 1) := by
  have hl0 := Hlo_le_Hhi h.m0
  have hl1 := Hlo_le_Hhi h.m1
  have hm0 := H_mem n D0
  have hm1 := H_mem n D1
  have hle1 := P82.Hlo_le_H h.m1
  have hge := h.lo_ge
  have d0 : Hlo n D0 = Hhi n D0 → ((n : Int) + Hlo n D0) % 2 = 0 := unsplit_parity h.m0
  have e1 : Hlo n D1 = Hhi n D1 → ((n : Int) + Hlo n D1) % 2 = 0 := unsplit_parity h.m1
  unfold F
  omega

/-! ## The East-ace case of the special configuration -/

theorem Sand.noCfg_E (h : Sand n D0 D1 C0 C1) (hE : eastAce n D0 = true)
    (c1 : Hhi n D1 = Hlo n D1 + 1) (c2 : Hlo n D0 = Hlo n D1 + 1)
    (c3 : Hhi n D0 = Hlo n D0 + 1) (c4 : H n D1 = Hlo n D1) (c5 : H n D0 = Hhi n D0)
    (c6 : ((n : Int) + Hlo n D1) % 2 = 1) : False := by
  have hne0 : Hlo n D0 ≠ Hhi n D0 := by omega
  have hne1 : Hlo n D1 ≠ Hhi n D1 := by omega
  have hs0 := Hbars_split h.m0 hne0
  have hs1 := Hbars_split h.m1 hne1
  have hn1 : 1 ≤ n := by omega
  have cls := class_of_H_eq_Hhi hne0 c5
  have cIV : ClassIV n D0 := by
    rcases cls with c | c | c | c
    · simp [ClassI, hE] at c
    · simp [ClassII, hE] at c
    · simp [ClassIII, hE] at c
    · exact c
  obtain ⟨l, hl1, hl2, hl3, hl4, hAnn, hTl, hE2, k0, hk0⟩ :=
    CaseIV.classIV_facts h.m0 hn1 hne0 cIV
  have hl : l = Hlo n D1 + 1 := by omega
  generalize ha : Hlo n D1 = a at *
  subst hl
  have ha1 : -1 ≤ a := by
    by_contra hcon
    have ha2 : a = -2 := by omega
    subst ha2
    have hH0 : Hhi n D0 = 0 := by omega
    have hT0 : T n D0 0 < 0 := by have := hs0.2.2.2.2; rwa [hH0] at this
    have hTd : T n D0 0 = isum 1 n (fun i => A n D0 i (i + 0)) := rfl
    have e1 : isum 1 n (fun i => A n D0 i (i + 0)) =
        A n D0 1 (1 + 0) + isum 2 n (fun i => A n D0 i (i + 0)) := by
      have := CaseIV.isum_peel (lo := 1) (hi := n) (by omega) (fun i => A n D0 i (i + 0))
      simpa using this
    have e2 := CaseIII.isum_snoc (lo := 2) (hi := n) (fun i => A n D0 i (i + 0)) (by omega)
    norm_num at hE2
    have hpar := T_parity h.m0 (k := 0) (by omega) (by omega)
    have hA1 := A_pm h.m0 (i := 1) (j := 1) le_rfl (by omega) le_rfl (by omega)
    simp only [add_zero] at e1 e2 hTd
    have hA11 : A n D0 1 1 = -1 := by omega
    have hC : C0 1 = 0 := by
      obtain ⟨hc0, -, hc2⟩ := h.p0 1 le_rfl (by omega)
      have := hc2 1 le_rfl (by omega)
      omega
    have hC1 : 0 ≤ C1 1 := (h.p1 1 le_rfl (by omega)).1
    have hst := h.T_ge_strict (k := -1) (by omega) (by omega) (p := 1) le_rfl (by omega)
      (by omega) (by omega)
    rw [show (-1 : Int) + 1 = 0 by norm_num] at hst
    have h3 := hs1.2.2.2.2
    have h4 : Hhi n D1 = -1 := by omega
    rw [h4] at h3
    omega
  have hE1D1 : condE1 n D1 = true := by
    simp only [condE1, decide_eq_true_eq]; omega
  have hE2D1 : condE2 n D1 = true := by
    simp only [condE2, decide_eq_true_eq]
    rw [c1]
    have hM : (n : Int) - 1 - (a + 1) = ((n : Int) - 1 - (a + 1 + 1)) + 1 := by ring
    rw [hM]
    by_cases hM0 : (n : Int) - 1 - (a + 1 + 1) < 1
    · rw [isum_of_lt (by omega)]
    · have hsucc := CaseIV.isum_succ (lo := 2) (hi := (n : Int) - 1 - (a + 1 + 1)) (by omega)
        (fun i => A n D1 i (i + (a + 1)))
      beta_reduce at hsucc
      have hmono : isum 2 ((n : Int) - 1 - (a + 1 + 1)) (fun i => A n D0 i (i + (a + 1 + 1))) ≤
          isum 2 ((n : Int) - 1 - (a + 1 + 1)) (fun i => A n D1 i (i + (a + 1))) :=
        CaseIV.isum_mono (fun i hi1 hi2 => by
          have := h.A_ge (p := i) (q := i + (a + 1)) (by omega) (by omega) (by omega) (by omega)
          rw [show i + (a + 1) + 1 = i + (a + 1 + 1) by ring] at this; exact this)
      have hpar := CaseIV.isum_parity (lo := 2) (hi := (n : Int) - 1 - (a + 1 + 1) + 1)
        (f := fun i => A n D1 i (i + (a + 1))) (by omega)
        (fun i hi1 hi2 => A_pm h.m1 (by omega) (by omega) (by omega) (by omega))
      have hlast := A_bounds n D1 ((n : Int) - 1 - (a + 1 + 1) + 1)
        (((n : Int) - 1 - (a + 1 + 1) + 1) + (a + 1))
      omega
  have hE3D1 : condE3 n D1 = true := by
    rw [condE3_iff hE1D1]
    obtain ⟨k, hk1, hk2, hS1, hS2, -⟩ :=
      CaseIV.lemma92 h.m0 (l := a + 1) (by omega) (by omega) ⟨k0, hk0⟩
    unfold CaseIV.S1 at hS1
    unfold CaseIV.S2 at hS2
    refine ⟨k, ?_, ?_⟩
    · rw [ha]
      refine lt_of_lt_of_le hS1 (CaseIV.isum_mono (fun i hi1 hi2 => ?_))
      have := h.A_ge (p := i) (q := i + a) (by omega) (by omega) (by omega) (by omega)
      rw [show i + a + 1 = i + (a + 1) by ring] at this; exact this
    · rw [c1]
      have hM : (n : Int) - (a + 1) - 1 = ((n : Int) - (a + 1 + 1) - 1) + 1 := by ring
      rw [hM]
      have hsucc := CaseIV.isum_succ (lo := 2 * k + 1) (hi := (n : Int) - (a + 1 + 1) - 1)
        (by omega) (fun i => A n D1 i (i + (a + 1)))
      beta_reduce at hsucc
      have hmono : isum (2 * k + 1) ((n : Int) - (a + 1 + 1) - 1)
            (fun i => A n D0 i (i + (a + 1 + 1))) ≤
          isum (2 * k + 1) ((n : Int) - (a + 1 + 1) - 1) (fun i => A n D1 i (i + (a + 1))) :=
        CaseIV.isum_mono (fun i hi1 hi2 => by
          have := h.A_ge (p := i) (q := i + (a + 1)) (by omega) (by omega) (by omega) (by omega)
          rw [show i + (a + 1) + 1 = i + (a + 1 + 1) by ring] at this; exact this)
      have hlast := A_bounds n D1 ((n : Int) - (a + 1 + 1) - 1 + 1)
        (((n : Int) - (a + 1 + 1) - 1 + 1) + (a + 1))
      omega
  have hAce1 : eastAce n D1 = true := h.ace ▸ hE
  have hH : H n D1 = Hhi n D1 := by
    unfold H
    rw [ite_eq_right (by omega : ¬ Hlo n D1 = Hhi n D1), ite_eq_left hAce1, hE1D1, hE2D1, hE3D1]
    simp
  omega

/-! ## The West-ace case of the special configuration -/

theorem isum_shift1 (lo hi : Int) (g : Int → Int) :
    isum lo hi (fun i => g (i - 1)) = isum (lo - 1) (hi - 1) g := by
  have := CaseIII.isum_shift (lo := lo - 1) (hi := hi - 1) (fun i => g (i - 1)) 1
  rw [show lo - 1 + 1 = lo by ring, show hi - 1 + 1 = hi by ring] at this
  rw [this]
  exact CaseIII.isum_congr (fun i _ _ => by simp)

theorem isum_shift1' (lo hi : Int) (g f : Int → Int) (hf : ∀ i, f i = g (i - 1)) :
    isum lo hi f = isum (lo - 1) (hi - 1) g := by
  rw [← isum_shift1]; exact CaseIII.isum_congr (fun i _ _ => hf i)

theorem Sand.noCfg_W (h : Sand n D0 D1 C0 C1) (hE : eastAce n D0 = false)
    (c1 : Hhi n D1 = Hlo n D1 + 1) (c2 : Hlo n D0 = Hlo n D1 + 1)
    (c3 : Hhi n D0 = Hlo n D0 + 1) (c4 : H n D1 = Hlo n D1) (c5 : H n D0 = Hhi n D0)
    (c6 : ((n : Int) + Hlo n D1) % 2 = 1) : False := by
  have hne0 : Hlo n D0 ≠ Hhi n D0 := by omega
  have hne1 : Hlo n D1 ≠ Hhi n D1 := by omega
  have hs0 := Hbars_split h.m0 hne0
  have hs1 := Hbars_split h.m1 hne1
  have hn1 : 1 ≤ n := by omega
  have hE1 : eastAce n D1 = false := h.ace ▸ hE
  have hW0 : ¬ (condW1 n D0 = true ∧ condW2 n D0 = true ∧ condW3 n D0 = true) := by
    intro ⟨a1, a2, a3⟩
    have : H n D0 = Hlo n D0 := by
      unfold H
      rw [ite_eq_right hne0]
      simp [hE, a1, a2, a3]
    omega
  have hW1 : condW1 n D1 = true ∧ condW2 n D1 = true ∧ condW3 n D1 = true := by
    by_contra hc
    have : H n D1 = Hhi n D1 := by
      unfold H
      rw [ite_eq_right hne1]
      simp [hE1]
      intro a1 a2 a3
      exact absurd ⟨a1, a2, a3⟩ hc
    omega
  obtain ⟨w1, w2, w3⟩ := hW1
  have w1' : Hlo n D1 ≤ 0 := by simpa [condW1] using w1
  have w2' := w2
  simp only [condW2, decide_eq_true_eq] at w2'
  rw [condW3_iff w1] at w3
  obtain ⟨kk, hkk1, hkk2⟩ := w3
  generalize ha : Hlo n D1 = a at *
  have hLo0 : Hlo n D0 = a + 1 := by omega
  have hHi0 : Hhi n D0 = a + 2 := by omega
  have hHi1 : Hhi n D1 = a + 1 := by omega
  have ha0 : a ≤ -1 := by
    by_contra hcon
    have ha2 : a = 0 := by omega
    subst ha2
    have hT1 : T n D1 0 = isum 1 n (fun i => A n D1 i (i + 0)) := rfl
    have e1 : isum 1 n (fun i => A n D1 i (i + 0)) =
        A n D1 1 (1 + 0) + isum 2 n (fun i => A n D1 i (i + 0)) := by
      have := CaseIV.isum_peel (lo := 1) (hi := n) (by omega) (fun i => A n D1 i (i + 0))
      simpa using this
    have e2 := CaseIII.isum_snoc (lo := 2) (hi := n) (fun i => A n D1 i (i + 0)) (by omega)
    simp only [add_zero, sub_zero] at e1 e2 hT1 w2'
    have hA11 := A_bounds n D1 1 1
    have hAnn : A n D1 n n = 1 := by
      have := (eastAce_iff h.m1 hn1).not.1 (by simp [hE1])
      rcases A_pm h.m1 (i := n) (j := n) (by omega) le_rfl (by omega) le_rfl with x | x
      · exact x
      · exact absurd x this
    have hTpos : 0 < T n D0 1 := by
      have := hs0.2.2.2.1; rwa [hLo0] at this
    have hpar := T_parity h.m0 (k := 1) (by omega) (by omega)
    obtain ⟨-, hCn, hc2⟩ := h.p0 n (by omega) le_rfl
    obtain ⟨-, -, hc1⟩ := h.p1 n (by omega) le_rfl
    have hc1n := (hc1 n (by omega) le_rfl).1 hAnn
    have hst := h.T_ge_strict (k := 0) (by omega) (by omega) (p := n) (by omega) le_rfl
      (by omega) (by omega)
    rw [show (0 : Int) + 1 = 1 by norm_num] at hst
    omega
  have hW1D0 : condW1 n D0 = true := by simp only [condW1, decide_eq_true_eq]; omega
  have hW2D0 : condW2 n D0 = true := by
    simp only [condW2, decide_eq_true_eq]
    rw [hLo0]
    have hle : isum 2 ((n : Int) - 1 + (a + 1)) (fun i => A n D0 (i - (a + 1)) i) ≤
        isum 2 ((n : Int) - 1 + (a + 1)) (fun i => A n D1 (i - 1 - a) (i - 1)) :=
      CaseIV.isum_mono (fun i hi1 hi2 => by
        have := h.A_ge (p := i - (a + 1)) (q := i - 1) (by omega) (by omega) (by omega) (by omega)
        rw [show i - 1 + 1 = i by ring] at this
        rw [show i - 1 - a = i - (a + 1) by ring]; exact this)
    have hup : isum 2 ((n : Int) - 1 + (a + 1)) (fun i => A n D1 (i - 1 - a) (i - 1)) =
        isum 1 ((n : Int) - 1 + a) (fun j => A n D1 (j - a) j) := by
      rw [show (n : Int) - 1 + a = ((n : Int) - 1 + (a + 1)) - 1 by ring,
        show (1 : Int) = 2 - 1 by norm_num]
      exact isum_shift1 2 _ (fun j => A n D1 (j - a) j)
    have hcons : isum 1 ((n : Int) - 1 + a) (fun j => A n D1 (j - a) j) ≤
        1 + isum 2 ((n : Int) - 1 + a) (fun j => A n D1 (j - a) j) := by
      have := A_bounds n D1 (1 - a) 1
      by_cases hM : 1 ≤ (n : Int) - 1 + a
      · rw [CaseIV.isum_peel hM]; norm_num; omega
      · rw [isum_of_lt (lo := 1) (hi := (n : Int) - 1 + a) (by omega),
          isum_of_lt (lo := 2) (hi := (n : Int) - 1 + a) (by omega)]
        omega
    have hpar := CaseIV.isum_parity (lo := 2) (hi := (n : Int) - 1 + (a + 1))
      (f := fun i => A n D0 (i - (a + 1)) i) (by omega)
      (fun i hi1 hi2 => A_pm h.m0 (by omega) (by omega) (by omega) (by omega))
    have hb := A_bounds n D1 (1 - a) 1
    omega
  have hW3D0 : condW3 n D0 = true := by
    rw [condW3_iff hW1D0]
    rw [hHi1] at hkk1
    obtain ⟨k, hk1, hk2, hS1, hS2, hv⟩ := CaseIII.lemma92
      (u := fun i => A n D1 (i - (a + 1)) i) (v := fun i => A n D1 (i - a) i)
      (M := (n : Int) + a - 1)
      (fun i hi1 hi2 => A_pm h.m1 (by omega) (by omega) (by omega) (by omega))
      (fun i hi1 hi2 => A_pm h.m1 (by omega) (by omega) (by omega) (by omega))
      (fun i hi1 hi2 => CaseIV.A_le h.m1 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) hkk1 hkk2
    rw [hHi0, hLo0]
    refine ⟨k + 1, ?_, ?_⟩
    · have hle : isum 2 (2 * (k + 1)) (fun i => A n D0 (i - (a + 2)) i) ≤
          isum 2 (2 * (k + 1)) (fun i => A n D1 (i - 1 - (a + 1)) (i - 1)) :=
        CaseIV.isum_mono (fun i hi1 hi2 => by
          have := h.A_ge (p := i - (a + 2)) (q := i - 1) (by omega) (by omega) (by omega)
            (by omega)
          rw [show i - 1 + 1 = i by ring] at this
          rw [show i - 1 - (a + 1) = i - (a + 2) by ring]; exact this)
      have hup : isum 2 (2 * (k + 1)) (fun i => A n D1 (i - 1 - (a + 1)) (i - 1)) =
          isum 1 (2 * k + 1) (fun j => A n D1 (j - (a + 1)) j) := by
        rw [show 2 * k + 1 = 2 * (k + 1) - 1 by ring, show (1 : Int) = 2 - 1 by norm_num]
        exact isum_shift1' 2 _ (fun j => A n D1 (j - (a + 1)) j) _ (fun i => rfl)
      have hp := CaseIV.isum_peel (lo := 1) (hi := 2 * k + 1) (by omega)
        (fun j => A n D1 (j - (a + 1)) j)
      have hsn := CaseIII.isum_snoc (lo := 2) (hi := 2 * k + 1)
        (fun j => A n D1 (j - (a + 1)) j) (by omega)
      rw [show 2 * k + 1 - 1 = 2 * k by ring] at hsn
      norm_num at hp
      have hb := A_bounds n D1 (-a) 1
      have huv := CaseIV.A_le h.m1 (i := 2 * k + 1 - (a + 1)) (i' := 2 * k + 1 - a)
        (j := 2 * k + 1) (j' := 2 * k + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      omega
    · have hle : isum (2 * (k + 1) + 1) ((n : Int) + (a + 1) - 1)
            (fun i => A n D0 (i - (a + 1)) i) ≤
          isum (2 * (k + 1) + 1) ((n : Int) + (a + 1) - 1) (fun i => A n D1 (i - 1 - a) (i - 1)) :=
        CaseIV.isum_mono (fun i hi1 hi2 => by
          have := h.A_ge (p := i - (a + 1)) (q := i - 1) (by omega) (by omega) (by omega)
            (by omega)
          rw [show i - 1 + 1 = i by ring] at this
          rw [show i - 1 - a = i - (a + 1) by ring]; exact this)
      have hup : isum (2 * (k + 1) + 1) ((n : Int) + (a + 1) - 1)
          (fun i => A n D1 (i - 1 - a) (i - 1)) =
          isum (2 * k + 2) ((n : Int) + a - 1) (fun j => A n D1 (j - a) j) := by
        rw [show 2 * k + 2 = 2 * (k + 1) + 1 - 1 by ring,
          show (n : Int) + a - 1 = (n : Int) + (a + 1) - 1 - 1 by ring]
        exact isum_shift1' _ _ (fun j => A n D1 (j - a) j) _ (fun i => rfl)
      have hc := CaseIII.isum_cons (lo := 2 * k + 1) (hi := (n : Int) + a - 1)
        (fun j => A n D1 (j - a) j) (by omega)
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring] at hc
      have hpar := CaseIV.isum_parity (lo := 2 * k + 1) (hi := (n : Int) + a - 1)
        (f := fun j => A n D1 (j - a) j) (by omega)
        (fun i hi1 hi2 => A_pm h.m1 (by omega) (by omega) (by omega) (by omega))
      omega
  exact hW0 ⟨hW1D0, hW2D0, hW3D0⟩

theorem Sand.hold (h : Sand n D0 D1 C0 C1) : -2 ≤ F n (H n D1) + F n (-(H n D0)) := by
  rcases h.bars with h1 | ⟨c1, c2, c3, c4, c5, c6⟩
  · exact h1
  · exfalso
    cases hE : eastAce n D0
    · exact h.noCfg_W hE c1 c2 c3 c4 c5 c6
    · exact h.noCfg_E hE c1 c2 c3 c4 c5 c6

/-! ## Two replies of the same trick: the remaining deals are sandwiched -/

theorem sand_of_parent {d : List Bool} (hd : d ∈ deals (n + 1)) {i j₀ j : Int}
    (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) (hj₀1 : 1 ≤ j₀) (hj₀2 : j₀ ≤ n + 1) (hj1 : 1 ≤ j)
    (hjj : j < j₀) (hwin : A (n + 1) d i j₀ = -1)
    (hace : j₀ ≤ n ∨ eastAce (n + 1) d = false) :
    ∃ C0 C1 : Int → Int, Sand n (sub d i j₀) (sub d i j) C0 C1 := by
  have hd0 := isDel_sub hd hi1 hi2 hj₀1 hj₀2
  have hd1 := isDel_sub hd hi1 hi2 hj1 (by omega : j ≤ n + 1)
  obtain ⟨C, hC⟩ := P82.exists_prof hd
  obtain ⟨C0, hC0⟩ := P82.exists_prof hd0.mem'
  obtain ⟨C1, hC1⟩ := P82.exists_prof hd1.mem'
  refine ⟨C0, C1, hd0.mem', hd1.mem', hC0, hC1, ?_, ?_, ?_⟩
  · intro p hp1 hp2
    have e0 := P82.prof_del hd0 hC hC0 hp1 hp2
    have e1 := P82.prof_del hd1 hC hC1 hp1 hp2
    split_ifs at e0 e1 <;> omega
  · intro p hp1 hp2
    have e0 := P82.prof_del hd0 hC hC0 hp1 hp2
    have e1 := P82.prof_del hd1 hC hC1 hp1 hp2
    split_ifs at e0 e1 <;> omega
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have e0 : sub d i j₀ = [] :=
        List.eq_nil_of_length_eq_zero (by simpa using (mem_deals.1 hd0.mem').1)
      have e1 : sub d i j = [] :=
        List.eq_nil_of_length_eq_zero (by simpa using (mem_deals.1 hd1.mem').1)
      rw [e0, e1]
    · have hn1 : 1 ≤ n := hn
      have en0 := hd0.entry n n (by omega) le_rfl (by omega) le_rfl
      have en1 := hd1.entry n n (by omega) le_rfl (by omega) le_rfl
      have key : A n (sub d i j₀) n n = A n (sub d i j) n n := by
        rw [en0, en1]
        by_cases hjn : j₀ ≤ n
        · rw [ite_eq_right (by omega : ¬ (n : Int) < j₀), ite_eq_right (by omega : ¬ (n : Int) < j)]
        · have h1 : eastAce (n + 1) d = false := hace.resolve_left hjn
          have hj0 : j₀ = n + 1 := by omega
          subst hj0
          have hnot : ¬ A (n + 1) d (n + 1) (n + 1) = -1 := fun x =>
            absurd ((eastAce_iff hd (by omega)).2 x) (by simp [h1])
          have hA1 : A (n + 1) d (n + 1) (n + 1) = 1 := by
            rcases A_pm hd (i := n + 1) (j := n + 1) (by omega) (by omega) (by omega) (by omega)
              with x | x
            · exact x
            · exact absurd x hnot
          have hin : i ≠ n + 1 := fun e => by subst e; omega
          rw [ite_eq_right (by omega : ¬ (n : Int) < j), ite_eq_left (by omega : (n : Int) < n + 1),
            ite_eq_right (by omega : ¬ (n : Int) < i)]
          have := A_mono hd (i := n + 1) (j := n + 1) (i' := n + 1) (j' := n) (by omega) le_rfl
            (by omega) (by omega) (by omega) (by omega) hA1
          rw [this, hA1]
      have e0 := eastAce_iff hd0.mem' hn1
      have e1 := eastAce_iff hd1.mem' hn1
      rw [Bool.eq_iff_iff]
      rw [e0, e1, key]

end Sandwich

/-- Hold-up inequality at the level of payoffs, from the continuation inequality at list level
(used when the cheapest winner is the ace). -/
private theorem core_of_list {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1)) {i j₀ j : Int}
    (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) (hj1 : 1 ≤ j₀) (hj2 : j₀ ≤ n + 1) (hjj1 : 1 ≤ j)
    (hjj2 : j ≤ n + 1) (hwin : A (n + 1) d i j₀ = -1) (hlt : A (n + 1) d i j = 1)
    (hl : -2 ≤ V n ((leaderHand d).erase (wCard d i)) ((followerHand d).erase (eCard d j)) +
        V n ((followerHand d).erase (eCard d j₀)) ((leaderHand d).erase (wCard d i))) :
    payV n d i j₀ ≤ payV n d i j := by
  have hlt0 : wCard d i < eCard d j₀ := lt_of_A_eq_neg_one hd hi1 hi2 hj1 hj2 hwin
  have hlt1 := lt_of_A_eq_one hd hi1 hi2 hjj1 hjj2 hlt
  rw [← pay_eq_payV' hd hi1 hi2 hj1 hj2, ← pay_eq_payV' hd hi1 hi2 hjj1 hjj2]
  unfold pay
  rw [ite_eq_right (by omega : ¬ (wCard d i > eCard d j₀)), ite_eq_left hlt1]
  omega

/-- Reduction: given the hold-up inequality for every `j < j₀`, the cheapest winner `j₀` is at
least as good for East as every other reply (a more expensive winner is dominated by monotonicity,
`mono`). -/
private theorem reduce {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1)) {i j₀ : Int}
    (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) (hj1 : 1 ≤ j₀) (hj2 : j₀ ≤ n + 1)
    (hwin : A (n + 1) d i j₀ = -1)
    (core : ∀ j : Int, 1 ≤ j → j < j₀ → payV n d i j₀ ≤ payV n d i j) :
    ∀ j : Int, 1 ≤ j → j ≤ n + 1 → payV n d i j₀ ≤ payV n d i j := by
  intro j hjj1 hjj2
  have hg := (good_of_mem_deals hd).1
  have haL := wCard_mem hd hi1 hi2
  have hb₀ := eCard_mem hd hj1 hj2
  have hlt0 : wCard d i < eCard d j₀ := lt_of_A_eq_neg_one hd hi1 hi2 hj1 hj2 hwin
  rcases lt_trichotomy j j₀ with h | rfl | h
  · exact core j hjj1 h
  · exact le_refl _
  · rw [← pay_eq_payV' hd hi1 hi2 hj1 hj2, ← pay_eq_payV' hd hi1 hi2 hjj1 hjj2]
    have hn0 : ¬ (wCard d i > eCard d j₀) := by omega
    have hle : eCard d j₀ ≤ eCard d j := eCard_le hd hj1 h.le hjj2
    have hne : eCard d j₀ ≠ eCard d j := fun e => by
      have := eCard_inj hd hj1 hj2 hjj1 hjj2 e; omega
    have hlt : eCard d j₀ < eCard d j := lt_of_le_of_ne hle hne
    have hb' := eCard_mem hd hjj1 hjj2
    unfold pay
    rw [ite_eq_right hn0, ite_eq_right (by omega)]
    have hg' := hg.erase haL hb'
    have hm := (mono (L := (followerHand d).erase (eCard d j))
      (R := (leaderHand d).erase (wCard d i)) (x := eCard d j₀) (y := eCard d j) hg'.symm
      ((List.mem_erase_of_ne hne).2 hb₀) hlt hg.nodupR.not_mem_erase
      (fun h' => hg.disj _ (List.mem_of_mem_erase h') hb')).1
    have hp : (eCard d j :: ((followerHand d).erase (eCard d j)).erase (eCard d j₀)).Perm
        ((followerHand d).erase (eCard d j₀)) := by
      rw [List.erase_comm]
      exact (List.perm_cons_erase ((List.mem_erase_of_ne hne.symm).2 hb')).symm
    rw [V_perm hp (List.Perm.refl _)] at hm
    omega

/-- **Theorem 9.4 (p. 29).** *There is no point in holding up if one can take the trick with a
card smaller than the ace.*

West leads `W_i`. East's cheapest winning card is `E_{j₀}` (`A i j₀ = −1` and `A i j = 1` for
`j < j₀`), and it is not the ace (the highest card in play): either it is not East's top card
(`j₀ ≤ n`), or West holds the ace (`eastAce = false`). Then East's optimal value is attained by
taking with `E_{j₀}`: against every reply `j`, West's resulting game value `payV n d i j` is
at least `payV n d i j₀`. -/
theorem no_point_in_holding_up {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1)) {i j₀ : Int}
    (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) (hj1 : 1 ≤ j₀) (hj2 : j₀ ≤ n + 1)
    (hwin : A (n + 1) d i j₀ = -1) (hcheap : ∀ j : Int, 1 ≤ j → j < j₀ → A (n + 1) d i j = 1)
    (hace : j₀ ≤ n ∨ eastAce (n + 1) d = false) :
    ∀ j : Int, 1 ≤ j → j ≤ n + 1 → payV n d i j₀ ≤ payV n d i j := by
  refine reduce hd hi1 hi2 hj1 hj2 hwin (fun j hjj h => ?_)
  obtain ⟨C0, C1, hS⟩ := sand_of_parent hd hi1 hi2 hj1 hj2 hjj h hwin hace
  have hh := hS.hold
  rw [payV_eq (W91.value n) hd hi1 hi2 hj1 hj2, payV_eq (W91.value n) hd hi1 hi2 hjj (by omega)]
  unfold payD
  rw [ite_eq_right (by rw [hwin]; omega), ite_eq_left (hcheap j hjj h)]
  omega

/-- **Lemma 9.3 (p. 19).** *There is no point in holding up if the opponent leads his smallest
card; taking the trick as cheaply as possible is at least as good as holding up.*

West leads his lowest card `W_1`; East's cheapest winner is `E_{j₀}` (`A 1 j₀ = −1` and
`A 1 j = 1` for `j < j₀`). Then `payV n d 1 j₀ ≤ payV n d 1 j` for every reply `j`.
(No restriction on the ace, unlike Theorem 9.4.) -/
theorem no_point_in_holding_up_smallest {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1))
    {j₀ : Int} (hj1 : 1 ≤ j₀) (hj2 : j₀ ≤ n + 1)
    (hwin : A (n + 1) d 1 j₀ = -1) (hcheap : ∀ j : Int, 1 ≤ j → j < j₀ → A (n + 1) d 1 j = 1) :
    ∀ j : Int, 1 ≤ j → j ≤ n + 1 → payV n d 1 j₀ ≤ payV n d 1 j := by
  by_cases hace : j₀ ≤ n ∨ eastAce (n + 1) d = false
  · exact no_point_in_holding_up hd le_rfl (by omega) hj1 hj2 hwin hcheap hace
  · have hj0 : j₀ = n + 1 := by omega
    have hea : eastAce (n + 1) d = true := by simpa using (not_or.1 hace).2
    subst hj0
    refine reduce hd le_rfl (by omega) hj1 hj2 hwin (fun j hjj h => ?_)
    have hg := (good_of_mem_deals hd).1
    have hne : eCard d j ≠ eCard d (n + 1) := fun e => by
      have := eCard_inj hd hjj (by omega) hj1 hj2 e; omega
    have hwA : wCard d (n + 1) < eCard d (n + 1) := by
      unfold eastAce at hea; simpa using hea
    refine core_of_list hd le_rfl (by omega) hj1 hj2 hjj (by omega) hwin (hcheap j hjj h) ?_
    refine hold_up_core_ace hg (wCard_mem hd le_rfl (by omega))
      (fun x hx => (wCard_bounds hd hx).1) (eCard_mem hd hjj (by omega))
      (eCard_mem hd hj1 hj2) hne
      (fun x hx => lt_of_le_of_lt (wCard_bounds hd hx).2 hwA) ?_
    intro c hc hcb
    have hcb' : c ≤ eCard d ((n : Int) + 1) := by
      have := (eCard_bounds hd hc).2; push_cast at this; exact this
    have hcne : c ≠ wCard d 1 := fun e => hg.disj _ (e ▸ wCard_mem hd le_rfl (by omega)) hc
    have hmin : ∀ c ∈ followerHand d, wCard d 1 < c → eCard d ((n : Int) + 1) ≤ c := by
      intro c hc hac
      obtain ⟨k, hk, rfl⟩ := exists_getD_of_mem hc
      rw [length_followerHand hd] at hk
      have e : (followerHand d).getD k 0 = eCard d ((k : Int) + 1) := by simp [eCard]
      rw [e] at hac ⊢
      by_cases hkj : ((k : Int) + 1) < (n : Int) + 1
      · have := lt_of_A_eq_one hd le_rfl (by omega) (by omega) (by omega)
          (hcheap _ (by omega) hkj)
        omega
      · exact eCard_le hd (by omega) (by omega) (by push_cast; omega)
    by_contra hlt
    have hlt' : wCard d 1 < c := by omega
    have := hmin c hc hlt'
    omega

end HoldUp
end Paper
end Whist
