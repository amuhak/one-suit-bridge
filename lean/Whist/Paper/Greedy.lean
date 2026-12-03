import Whist.W91.Main

/-!
# Wästlund §6: Greedy Whist (Theorems 6.1 and 6.2)

Reference: J. Wästlund, *A solution of two-person single-suit whist*, Electron. J. Combin. 12
(2005), #R43, §6 (pp. 8-10).

Greedy Whist is whist in which the player who plays second must take the trick if he can
(`replies`, `VG`).  With `H̲ ≤ H̄` as in `Whist/Wastlund.lean`, `HGreedy` is `H̄` if `H̄ > 0`,
`H̲` if `H̲ < 0` and `0` otherwise (eq. (10)).

* `greedy_value_lead`, `greedy_value_east_leads`, `greedy_tricks`: Theorem 6.1 (value).
* `greedy_normal_lead`, `greedy_normal_reply_win`, `greedy_normal_reply_lose`: the normal
  strategy attains the value in every position (the "normal strategy is optimal" half).
* `greedy_majority`: Theorem 6.2.

Proof: induction as for Theorem 8.2 (`Whist/W91/P82.lean`), re-using its lemmas on the
diagonal sums `T`.  `H_Greedy ≥ x` is read off the signs of `T`: `T_x ≥ 0` for `x ≤ 0`, and
`T_{x-1} > 0` for `x > 0` (`le_HG_of_T_nonneg`, `le_HG_of_T_pos`).
-/

namespace Whist
namespace Paper
namespace Greedy

open W91

/-! ## Greedy Whist -/

/-- The greedy rule: the player holding `R` who plays second against the card `a` may play `b`
iff `b` beats `a`, or none of his cards beats `a`. -/
def greedyOK (R : List Nat) (a b : Nat) : Bool :=
  decide (a < b) || R.all (fun c => !decide (a < c))

/-- The cards the follower may play against the lead `a`: if he can take the trick he must. -/
def replies (a : Nat) (R : List Nat) : List Nat := R.filter (greedyOK R a)

/-- Minimax value of Greedy Whist (leader tricks minus follower tricks) with `n` cards in each
hand; as `V`, but the follower's replies are restricted by the greedy rule. -/
def VG : Nat → List Nat → List Nat → Int
  | 0, _, _ => 0
  | n + 1, L, R =>
    maxOver (fun a => minOver (fun b =>
      if a > b then 1 + VG n (L.erase a) (R.erase b)
      else -1 - VG n (R.erase b) (L.erase a)) (replies a R)) L

def payG (n : Nat) (L R : List Nat) (a b : Nat) : Int :=
  if a > b then 1 + VG n (L.erase a) (R.erase b) else -1 - VG n (R.erase b) (L.erase a)

theorem VG_succ (n : Nat) (L R : List Nat) :
    VG (n + 1) L R = maxOver (fun a => minOver (fun b => payG n L R a b) (replies a R)) L := rfl

theorem VG_map (f : Nat → Nat) : ∀ {n L R},
    (∀ x, x ∈ L ∨ x ∈ R → ∀ y, y ∈ L ∨ y ∈ R → x < y → f x < f y) →
    VG n (L.map f) (R.map f) = VG n L R
  | 0, _, _, _ => rfl
  | n + 1, L, R, hf => by
    rw [VG_succ, VG_succ, maxOver_map]
    refine maxOver_congr (fun _ => Iff.rfl) (fun a ha => ?_)
    have inj : ∀ x, x ∈ L ∨ x ∈ R → ∀ y, y ∈ L ∨ y ∈ R → f x = f y → x = y := by
      intro x hx y hy e
      rcases Nat.lt_trichotomy x y with h | h | h
      · have := hf x hx y hy h; omega
      · exact h
      · have := hf y hy x hx h; omega
    have hlt : ∀ b ∈ R, (f a < f b ↔ a < b) := by
      intro b hb
      constructor
      · intro h
        rcases Nat.lt_trichotomy a b with h' | h' | h'
        · exact h'
        · subst h'; omega
        · have := hf b (.inr hb) a (.inl ha) h'; omega
      · intro h; exact hf a (.inl ha) b (.inr hb) h
    have hrep : replies (f a) (R.map f) = (replies a R).map f := by
      unfold replies
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro b hb
      simp only [Function.comp, greedyOK, List.all_map]
      have h1 : decide (f a < f b) = decide (a < b) := by simp [hlt b hb]
      have h2 : (R.all fun c => !decide (f a < f c)) = (R.all fun c => !decide (a < c)) := by
        rw [Bool.eq_iff_iff]
        simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
        constructor
        · intro h c hc; rw [← hlt c hc]; exact h c hc
        · intro h c hc; rw [hlt c hc]; exact h c hc
      rw [h1]
      simp only [Function.comp_def, h2]
    rw [hrep, minOver_map]
    refine minOver_congr (fun _ => Iff.rfl) (fun b hb => ?_)
    have hbR : b ∈ R := List.mem_of_mem_filter hb
    have hLe : (L.map f).erase (f a) = (L.erase a).map f :=
      erase_map_of_inj f a L (fun x hx => inj x (.inl hx) a (.inl ha))
    have hRe : (R.map f).erase (f b) = (R.erase b).map f :=
      erase_map_of_inj f b R (fun x hx => inj x (.inr hx) b (.inr hbR))
    have hsub : ∀ x, x ∈ L.erase a ∨ x ∈ R.erase b → x ∈ L ∨ x ∈ R := by
      rintro x (h | h)
      · exact .inl (List.mem_of_mem_erase h)
      · exact .inr (List.mem_of_mem_erase h)
    unfold payG
    rw [hLe, hRe, VG_map f (fun x hx y hy => hf x (hsub x hx) y (hsub y hy)),
      VG_map f (fun x hx y hy => hf x (hsub x hx.symm) y (hsub y hy.symm))]
    have hab : f a > f b ↔ a > b := by
      constructor
      · intro h
        rcases Nat.lt_trichotomy a b with h' | h' | h'
        · have := hf a (.inl ha) b (.inr hbR) h'; omega
        · subst h'; omega
        · exact h'
      · intro h; exact hf b (.inr hbR) a (.inl ha) h
    by_cases h : a > b
    · rw [ite_eq_left h, ite_eq_left (hab.2 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hab.1 h'))]

theorem replies_ne_nil {a : Nat} {R : List Nat} (hR : R ≠ []) : replies a R ≠ [] := by
  by_cases h : ∃ c ∈ R, a < c
  · obtain ⟨c, hc, hlt⟩ := h
    exact List.ne_nil_of_mem (a := c) (List.mem_filter.2 ⟨hc, by simp [greedyOK, hlt]⟩)
  · push Not at h
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil R hR
    refine List.ne_nil_of_mem (a := b) (List.mem_filter.2 ⟨hb, ?_⟩)
    simp only [greedyOK, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact Or.inr (fun c hc => not_lt.2 (h c hc))

/-! ## The recursion in matrix-index form -/

variable {n : Nat} {d : List Bool}

/-- West's actual score in Greedy Whist when the first trick is West's `i`-th card against
East's `j`-th (cf. `payV`). -/
def payVG (n : Nat) (d : List Bool) (i j : Int) : Int :=
  if A (n + 1) d i j = 1 then 1 + VG n (leaderHand (sub d i j)) (followerHand (sub d i j))
  else -1 - VG n (followerHand (sub d i j)) (leaderHand (sub d i j))

/-- East's `j`-th card is a legal reply to West's `i`-th: it beats it, or nothing East holds
does (equivalently `A i n+1 = 1`: all of East's cards are lower). -/
def Legal (n : Nat) (d : List Bool) (i j : Int) : Prop :=
  A (n + 1) d i j = -1 ∨ A (n + 1) d i (n + 1) = 1

theorem A_neg_iff (hd : d ∈ deals n) {i j : Int} (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hj1 : 1 ≤ j)
    (hj2 : j ≤ n) : A n d i j = -1 ↔ wCard d i < eCard d j := by
  have hne := wCard_ne_eCard hd hi1 hi2 hj1 hj2
  constructor
  · intro h
    by_contra hc
    have := A_eq_one hi1 hi2 hj1 hj2 (show eCard d j < wCard d i by omega)
    omega
  · exact A_eq_neg_one hi1 hi2 hj1 hj2

theorem A_one_iff (hd : d ∈ deals n) {i j : Int} (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hj1 : 1 ≤ j)
    (hj2 : j ≤ n) : A n d i j = 1 ↔ eCard d j < wCard d i := by
  have hne := wCard_ne_eCard hd hi1 hi2 hj1 hj2
  constructor
  · intro h
    by_contra hc
    have := A_eq_neg_one hi1 hi2 hj1 hj2 (show wCard d i < eCard d j by omega)
    omega
  · exact A_eq_one hi1 hi2 hj1 hj2

theorem mem_replies_iff (hd : d ∈ deals (n + 1)) {i j : Int} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1)
    (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) :
    eCard d j ∈ replies (wCard d i) (followerHand d) ↔ Legal n d i j := by
  unfold replies Legal
  rw [List.mem_filter]
  simp only [eCard_mem hd hj1 hj2, true_and, greedyOK, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  have hm : (1 : Int) ≤ (n : Int) + 1 := by omega
  have hm' : (n : Int) + 1 ≤ ((n + 1 : Nat) : Int) := by push_cast; omega
  rw [A_neg_iff hd hi1 hi2 hj1 hj2]
  have e1 := A_one_iff hd (n := n + 1) (i := i) (j := (n : Int) + 1) hi1 hi2 hm hm'
  have hij := wCard_ne_eCard hd (i := i) (j := (n : Int) + 1) hi1 hi2 hm hm'
  rw [e1]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      have := h _ (eCard_mem hd (i := (n : Int) + 1) hm hm')
      omega
  · rintro (h | h)
    · exact Or.inl h
    · right
      intro c hc
      obtain ⟨k, hk, rfl⟩ := exists_getD_of_mem hc
      rw [length_followerHand hd] at hk
      have : (followerHand d).getD k 0 = eCard d ((k : Int) + 1) := by simp [eCard]
      rw [this]
      have := eCard_le hd (i := (k : Int) + 1) (j := (n : Int) + 1) (by omega)
        (by omega) hm'
      omega

private theorem pay_eq_payVG (hd : d ∈ deals (n + 1)) {i j : Int} (hi1 : 1 ≤ i)
    (hi2 : i ≤ n + 1) (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) :
    payG n (leaderHand d) (followerHand d) (wCard d i) (eCard d j) = payVG n d i j := by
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
  have m1 := VG_map (n := n) (shift (wCard d i) (eCard d j)) (L := (leaderHand d).erase (wCard d i))
    (R := (followerHand d).erase (eCard d j)) (fun x hx y hy hxy =>
      shift_lt hab (rest x hx).1 (rest x hx).2 (rest y hy).1 (rest y hy).2 hxy)
  have m2 := VG_map (n := n) (shift (wCard d i) (eCard d j)) (L := (followerHand d).erase (eCard d j))
    (R := (leaderHand d).erase (wCard d i)) (fun x hx y hy hxy =>
      shift_lt hab (rest x hx.symm).1 (rest x hx.symm).2 (rest y hy.symm).1
        (rest y hy.symm).2 hxy)
  unfold payG payVG sub
  rw [hLq, hRq, m1, m2]
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · rw [ite_eq_right (by omega), ite_eq_right (by rw [A_eq_neg_one hi1 hi2 hj1 hj2 h]; omega)]
  · rw [ite_eq_left h, ite_eq_left (A_eq_one hi1 hi2 hj1 hj2 h)]

theorem VG_ge (hd : d ∈ deals (n + 1)) {x : Int}
    (h : ∃ i : Int, 1 ≤ i ∧ i ≤ n + 1 ∧ ∀ j : Int, 1 ≤ j → j ≤ n + 1 → Legal n d i j →
      x ≤ payVG n d i j) :
    x ≤ VG (n + 1) (leaderHand d) (followerHand d) := by
  obtain ⟨i, hi1, hi2, hx⟩ := h
  rw [VG_succ]
  refine le_trans ?_ (le_maxOver (wCard_mem hd hi1 hi2))
  have hne : replies (wCard d i) (followerHand d) ≠ [] :=
    replies_ne_nil (good_of_mem_deals hd).1.ne_nil_right
  obtain ⟨b, hb, e⟩ := minOver_mem
    (f := fun b => payG n (leaderHand d) (followerHand d) (wCard d i) b) hne
  rw [e]
  have hbR : b ∈ followerHand d := List.mem_of_mem_filter hb
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem hbR
  rw [length_followerHand hd] at hj
  have : (followerHand d).getD j 0 = eCard d ((j : Int) + 1) := by simp [eCard]
  rw [this] at hb ⊢
  rw [pay_eq_payVG hd hi1 hi2 (by omega) (by omega)]
  exact hx _ (by omega) (by omega) ((mem_replies_iff hd hi1 hi2 (by omega) (by omega)).1 hb)

theorem VG_le (hd : d ∈ deals (n + 1)) {x : Int}
    (h : ∀ i : Int, 1 ≤ i → i ≤ n + 1 → ∃ j : Int, 1 ≤ j ∧ j ≤ n + 1 ∧ Legal n d i j ∧
      payVG n d i j ≤ x) :
    VG (n + 1) (leaderHand d) (followerHand d) ≤ x := by
  rw [VG_succ]
  have hne : leaderHand d ≠ [] := (good_of_mem_deals hd).1.ne_nil_left
  obtain ⟨a, ha, e⟩ := maxOver_mem
    (f := fun a => minOver (fun b => payG n (leaderHand d) (followerHand d) a b)
      (replies a (followerHand d))) hne
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem ha
  rw [length_leaderHand hd] at hi
  rw [e]
  have hw : (leaderHand d).getD i 0 = wCard d ((i : Int) + 1) := by simp [wCard]
  obtain ⟨j, hj1, hj2, hL, hj⟩ := h ((i : Int) + 1) (by omega) (by omega)
  rw [hw]
  refine le_trans (minOver_le ((mem_replies_iff hd (by omega) (by omega) hj1 hj2).2 hL)) ?_
  rw [pay_eq_payVG hd (by omega) (by omega) hj1 hj2]
  exact hj


/-! ## Swapping the hands (copied from `W91/Symm.lean`, where these lemmas are private) -/

/-! ## Sums -/

private theorem isum_neg (lo hi : Int) (f : Int → Int) :
    isum lo hi (fun i => -f i) = -isum lo hi f := by
  unfold isum
  generalize (hi + 1 - lo).toNat = c
  induction c generalizing lo with
  | zero => rfl
  | succ c ih => simp only [sumFrom, ih]; ring

private theorem isum_congr {lo hi : Int} {f g : Int → Int} (h : ∀ i, f i = g i) :
    isum lo hi f = isum lo hi g := by
  rw [show f = g from funext h]

/-- A sum may be enlarged by zero terms. -/
private theorem isum_ext {a b a' b' : Int} {g : Int → Int} (h1 : a ≤ a') (h2 : a' ≤ b' + 1)
    (h3 : b' ≤ b) (hz : ∀ i, (i < a' ∨ b' < i) → g i = 0) : isum a b g = isum a' b' g := by
  have h : (b + 1 - a).toNat = (a' - a).toNat + ((b' + 1 - a').toNat + (b - b').toNat) := by omega
  have e1 : a + ((a' - a).toNat : Int) = a' := by omega
  have e2 : a' + ((b' + 1 - a').toNat : Int) = b' + 1 := by omega
  have hA : sumFrom g a (a' - a).toNat = 0 :=
    sumFrom_eq_zero fun i hi1 hi2 => hz i (Or.inl (by omega))
  have hC : sumFrom g (b' + 1) (b - b').toNat = 0 :=
    sumFrom_eq_zero fun i hi1 hi2 => hz i (Or.inr (by omega))
  unfold isum
  rw [h, sumFrom_add, sumFrom_add, hA, e1, e2, hC]
  simp

private theorem T_map_not (hd : d ∈ deals n) (k : Int) :
    T n (d.map not) k = -T n d (-k) := by
  unfold T
  have e1 : (isum 1 n fun i => A n (d.map not) i (i + k)) =
      -isum 1 n (fun i => A n d (i + k) i) := by
    rw [← isum_neg]; exact isum_congr fun i => A_map_not hd _ _
  rw [e1, neg_inj]
  set g : Int → Int := fun m => A n d m (m + -k) with hg
  have e2 : (isum 1 n fun i => A n d (i + k) i) = isum (1 + k) (n + k) g := by
    unfold isum
    rw [show ((n : Int) + k + 1 - (1 + k)).toNat = ((n : Int) + 1 - 1).toNat by omega,
      sumFrom_shift]
    refine congrArg (fun f => sumFrom f 1 _) (funext fun i => ?_)
    simp only [hg]; congr 1; ring
  rw [e2]
  have z1 : ∀ i, (i < 1 ∨ (n : Int) < i) → g i = 0 := fun i hi => A_out (by omega)
  have z2 : ∀ i, (i < 1 + k ∨ (n : Int) + k < i) → g i = 0 := fun i hi => A_out (by omega)
  rw [← isum_ext (a := min 1 (1 + k)) (b := max n (n + k)) (a' := 1 + k) (b' := n + k)
      (by omega) (by omega) (by omega) z2,
    isum_ext (a := min 1 (1 + k)) (b := max n (n + k)) (a' := 1) (b' := n) (by omega)
      (by omega) (by omega) z1]

/-! ## `(H̲, H̄)` -/

private theorem Hbars_swap_aux (hd : d ∈ deals n) :
    -Hhi n d ≤ Hlo n (d.map not) ∧ Hhi n (d.map not) ≤ -Hlo n d := by
  have hd' := map_not_mem_deals hd
  have hb := Hbars_bounds hd
  have hb' := Hbars_bounds hd'
  have hle := Hlo_le_Hhi hd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hb hb'; omega
  have hn' : 1 ≤ n := hn
  have a1 := A_map_not hd 1 n
  have a2 := A_map_not hd n 1
  have x1 := Hhi_eq_neg_n_iff hd hn'
  have x2 := Hlo_eq_n_iff hd hn'
  have y1 := Hlo_eq_n_iff hd' hn'
  have y2 := Hhi_eq_neg_n_iff hd' hn'
  have p1 := A_pm hd (i := n) (j := 1) (by omega) le_rfl le_rfl (by omega)
  have p2 := A_pm hd (i := 1) (j := n) le_rfl (by omega) (by omega) le_rfl
  constructor
  · by_cases h1 : Hhi n d = -n
    · have : Hlo n (d.map not) = n := y1.2 (by have := x1.1 h1; omega)
      omega
    · by_cases h2 : Hhi n d = n
      · omega
      · have hT := T_Hhi_nonpos hd (by omega) (by omega)
        have := le_Hlo_of_T_nonneg hd' (k := -Hhi n d) (by omega) (by omega)
          (by rw [T_map_not hd, neg_neg]; omega)
        exact this
  · by_cases h1 : Hlo n d = n
    · have : Hhi n (d.map not) = -n := y2.2 (by have := x2.1 h1; omega)
      omega
    · by_cases h2 : Hlo n d = -n
      · omega
      · have hT := T_Hlo_nonneg hd (by omega) (by omega)
        exact Hhi_le_of_T_nonpos hd' (k := -Hlo n d) (by omega) (by omega)
          (by rw [T_map_not hd, neg_neg]; omega)

private theorem map_not_map_not (d : List Bool) : (d.map not).map not = d := by
  simp [List.map_map, Function.comp_def]

private theorem Hlo_map_not (hd : d ∈ deals n) : Hlo n (d.map not) = -Hhi n d := by
  have h1 := Hbars_swap_aux hd
  have h2 := Hbars_swap_aux (map_not_mem_deals hd)
  rw [map_not_map_not] at h2
  omega

private theorem Hhi_map_not (hd : d ∈ deals n) : Hhi n (d.map not) = -Hlo n d := by
  have h1 := Hbars_swap_aux hd
  have h2 := Hbars_swap_aux (map_not_mem_deals hd)
  rw [map_not_map_not] at h2
  omega

/-! ## `H_Greedy` -/

/-- Wästlund's `H_Greedy` (eq. (10), p. 8): `H̄` if `H̄ > 0`, `H̲` if `H̲ < 0`, and `0` if
`H̲ = H̄ = 0` (the only case left). -/
def HGreedy (n : Nat) (d : List Bool) : Int :=
  if 0 < Hhi n d then Hhi n d else if Hlo n d < 0 then Hlo n d else 0

theorem Hlo_le_HG (hd : d ∈ deals n) : Hlo n d ≤ HGreedy n d := by
  have := Hlo_le_Hhi hd
  unfold HGreedy; split_ifs <;> omega

theorem HG_le_Hhi (hd : d ∈ deals n) : HGreedy n d ≤ Hhi n d := by
  have := Hlo_le_Hhi hd
  unfold HGreedy; split_ifs <;> omega

theorem HG_map_not (hd : d ∈ deals n) : HGreedy n (d.map not) = -HGreedy n d := by
  unfold HGreedy
  rw [Hlo_map_not hd, Hhi_map_not hd]
  have := Hlo_le_Hhi hd
  split_ifs <;> omega

/-- `T_x ≥ 0` forces `x ≤ H_Greedy`. -/
theorem le_HG_of_T_nonneg (hd : d ∈ deals n) {x : Int} (h1 : -(n : Int) < x) (h2 : x < n)
    (hT : 0 ≤ T n d x) : x ≤ HGreedy n d :=
  le_trans (le_Hlo_of_T_nonneg hd h1 h2 hT) (Hlo_le_HG hd)

/-- `T_{x-1} > 0` forces `x ≤ H_Greedy` for `x > 0`. -/
theorem le_HG_of_T_pos (hd : d ∈ deals n) {x : Int} (hx : 0 < x) (h2 : x - 1 < n)
    (hT : 0 < T n d (x - 1)) : x ≤ HGreedy n d := by
  have hH : x ≤ Hhi n d := by
    by_contra hlt
    rcases lt_or_eq_of_le (show Hhi n d ≤ x - 1 by omega) with h | h
    · have := T_neg_of_Hhi_lt hd (k := x - 1) h h2; omega
    · have := T_Hhi_nonpos hd (by omega) (by omega)
      rw [h] at this; omega
  unfold HGreedy; split_ifs <;> omega

theorem T_nonneg_of_le_HG (hd : d ∈ deals n) {x : Int} (h : x ≤ HGreedy n d) (hx : x ≤ 0)
    (h1 : -(n : Int) < x) : 0 ≤ T n d x := by
  have hlo : x ≤ Hlo n d := by
    have := Hlo_le_Hhi hd
    unfold HGreedy at h; split_ifs at h <;> omega
  rcases eq_or_lt_of_le hlo with he | hlt
  · rw [he]; exact T_Hlo_nonneg hd (by omega) (by omega)
  · exact le_of_lt (T_pos_of_lt_Hlo hd h1 hlt)

theorem T_pos_of_le_HG (hd : d ∈ deals n) {x : Int} (h : x ≤ HGreedy n d)
    (h1 : -(n : Int) < x - 1) : 0 < T n d (x - 1) := by
  have hH : x ≤ Hhi n d := le_trans h (HG_le_Hhi hd)
  have := Hlo_le_Hhi hd
  by_cases hlt : x - 1 < Hlo n d
  · exact T_pos_of_lt_Hlo hd h1 hlt
  · have he : x - 1 = Hlo n d := by omega
    have hne : Hlo n d ≠ Hhi n d := by omega
    have := (Hbars_split hd hne).2.2.2.1
    rw [he]; exact this

theorem T_out (h : (n : Int) ≤ k ∨ k ≤ -(n : Int)) : T n d k = 0 := by
  unfold T isum
  apply sumFrom_eq_zero
  intro i hi1 hi2
  apply A_out
  omega

/-! ## `T'` lower bounds for the remaining deal -/

theorem sumFrom_nonneg {f : Int → Int} (hf : ∀ p, 0 ≤ f p) : ∀ (lo : Int) (c : Nat),
    0 ≤ sumFrom f lo c
  | _, 0 => by simp [sumFrom]
  | lo, c + 1 => by
    simp only [sumFrom]
    have := sumFrom_nonneg hf (lo + 1) c
    have := hf lo
    omega

theorem sumFrom_ge_term {f : Int → Int} (hf : ∀ p, 0 ≤ f p) : ∀ (lo : Int) (c : Nat) (p0 : Int),
    lo ≤ p0 → p0 < lo + c → f p0 ≤ sumFrom f lo c
  | lo, 0, p0, h1, h2 => by simp at h2; omega
  | lo, c + 1, p0, h1, h2 => by
    simp only [sumFrom]
    have := sumFrom_nonneg hf (lo + 1) c
    by_cases he : p0 = lo
    · subst he; omega
    · have := sumFrom_ge_term hf (lo + 1) c p0 (by omega) (by push_cast at h2; omega)
      have := hf lo
      omega

/-- If every entry on diagonal `k` is `+1`, then `T_k ≥ 1` (for `|k| < n`). -/
theorem one_le_T_of_diag (k : Int) (hk1 : -(n : Int) < k) (hk2 : k < n)
    (h : ∀ p : Int, 1 ≤ p → p ≤ n → 1 ≤ p + k → p + k ≤ n → A n d p (p + k) = 1) :
    1 ≤ T n d k := by
  have hnn : ∀ p, 0 ≤ A n d p (p + k) := by
    intro p
    by_cases hv : 1 ≤ p ∧ p ≤ n ∧ 1 ≤ p + k ∧ p + k ≤ n
    · rw [h p hv.1 hv.2.1 hv.2.2.1 hv.2.2.2]; omega
    · rw [A_out hv]
  unfold T isum
  rw [show ((n : Int) + 1 - 1).toNat = n by omega]
  have := sumFrom_ge_term hnn 1 n (max 1 (1 - k)) (by omega) (by omega)
  have e := h (max 1 (1 - k)) (by omega) (by omega) (by omega) (by omega)
  omega

/-- The lead of Theorem 6.1, Case 1: West leads the normal card `i` and East takes the trick
(with any card `j'`).  Then `T_k ≥ 0` gives `T'_k ≥ 1`. -/
theorem TA1 {n : Nat} {d d' : List Bool} {i j j' : Int} (hd : d ∈ deals (n + 1))
    (hdel : IsDel n d d' i j') (he : A (n + 1) d i j' = -1)
    (M1 : A (n + 1) d i j = -1) (hj1 : 1 ≤ j) (hj2 : j ≤ (n : Int) + 1)
    (M2 : ∀ p q : Int, 1 ≤ p → p ≤ (n : Int) + 1 → 1 ≤ q → q ≤ (n : Int) + 1 →
      q - p < j - i → A (n + 1) d p q = 1)
    {k : Int} (hk1 : -(n : Int) < k) (hk2 : k < n) (hT : 0 ≤ T (n + 1) d k) :
    1 ≤ T n d' k := by
  have hi1 := hdel.i1
  have hi2 := hdel.i2
  have hj'1 := hdel.j1
  have hj'2 := hdel.j2
  have hjj : j ≤ j' := by
    by_contra hlt
    have h1 : A (n + 1) d i (j - 1) = 1 :=
      M2 i (j - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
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
    have hg : ∀ p : Int, 1 ≤ p → p ≤ (n : Int) → (C (P82.sg i p) - P82.sg i p) ≤ C' p - p := by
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
    have h1 := P82.T_ge hdel hC' hk1.le hk2.le (fun p => C p - p) hg
    have h2 := P82.T_Nc hd hC (k := k) (by omega) (by omega)
    have h3 : ¬ k ≤ C i - i := by omega
    simp only [h3, ite_false] at h1
    omega
  · apply one_le_T_of_diag k hk1 hk2
    intro p hp1 hp2 hq1 hq2
    rw [hdel.entry p (p + k) hp1 hp2 hq1 hq2]
    exact M2 (if p < i then p else p + 1) (if p + k < j' then p + k else p + k + 1)
      (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega) (by split_ifs <;> omega)

/-! ## One step of the induction (Cases 1–3 of the proof of Theorem 6.1) -/

/-- West's score for the first trick `(i, j)` if the remaining deal `d'` then has its
Theorem 6.1 value. -/
def payDG (n : Nat) (d d' : List Bool) (i j : Int) : Int :=
  if A (n + 1) d i j = 1 then 1 + F n (HGreedy n d') else -1 - F n (-HGreedy n d')

/-- Case 1, all of West's cards high: any lead wins every trick. -/
theorem leadG_high (hd : d ∈ deals (n + 1)) (hN : A (n + 1) d 1 (n + 1) = 1)
    {j : Int} (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) {d' : List Bool} (hdel : IsDel n d d' 1 j) :
    F (n + 1) (HGreedy (n + 1) d) ≤ payDG n d d' 1 j := by
  have hb := Hbars_bounds hd
  have hG2 := HG_le_Hhi hd
  push_cast at hb
  have hw : A (n + 1) d 1 j = 1 := A_mono hd le_rfl le_rfl (by omega) hj1 hj2 (by omega) hN
  have h1 := P82.HLall hN hdel
  have h2 := Hlo_le_HG hdel.mem'
  unfold payDG F
  simp only [hw, ↓reduceIte]
  push_cast
  omega

/-- Case 1, the normal lead: West leads `W_i`, where `A_{i,j} = −1` with `j − i` as small as
possible (`M1`, `M2`), and East takes the trick with any legal card `j'` (necessarily a
winning one).  Then West's payoff is at least `F (n+1) H_Greedy`. -/
theorem leadG_normal (hd : d ∈ deals (n + 1)) (hN' : A (n + 1) d 1 (n + 1) = -1)
    {i j j' : Int} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) (hj1 : 1 ≤ j) (hj2 : j ≤ (n : Int) + 1)
    (M1 : A (n + 1) d i j = -1)
    (M2 : ∀ p q : Int, 1 ≤ p → p ≤ (n : Int) + 1 → 1 ≤ q → q ≤ (n : Int) + 1 →
      q - p < j - i → A (n + 1) d p q = 1)
    (hL : Legal n d i j') {d' : List Bool} (hdel : IsDel n d d' i j') :
    F (n + 1) (HGreedy (n + 1) d) ≤ payDG n d d' i j' := by
  have hb := Hbars_bounds hd
  have hG1 := Hlo_le_HG hd
  have hG2 := HG_le_Hhi hd
  have hlh := Hlo_le_Hhi hd
  push_cast at hb
  have he : A (n + 1) d i j' = -1 := by
    rcases hL with h | h
    · exact h
    · exfalso
      have := A_mono hd (i := i) (j := n + 1) (i' := i) (j' := j) hi1 le_rfl (by omega)
        hj1 hj2 (by omega) h
      omega
  have hw : ¬ A (n + 1) d i j' = 1 := by omega
  have hsub := P82.Hlo_le_sub hd hN'
  have hd'1 := Hlo_le_HG hdel.mem'
  have hd'2 := (Hbars_bounds hdel.mem').1
  have key : HGreedy (n + 1) d ≤ HGreedy n d' := by
    set h := HGreedy (n + 1) d with hh
    by_cases hle : h ≤ -(n : Int)
    · omega
    by_cases h0 : h ≤ 0
    · have hT := T_nonneg_of_le_HG hd (le_refl h) h0 (by push_cast; omega)
      have := TA1 hd hdel he M1 hj1 hj2 M2 (k := h) (by omega) (by omega) hT
      exact le_HG_of_T_nonneg hdel.mem' (by omega) (by omega) (by omega)
    · have hT := T_pos_of_le_HG hd (le_refl h) (by push_cast; omega)
      have := TA1 hd hdel he M1 hj1 hj2 M2 (k := h - 1) (by omega) (by omega) hT.le
      exact le_HG_of_T_pos hdel.mem' (by omega) (by omega) (by omega)
  unfold payDG F
  simp only [hw, ↓reduceIte]
  push_cast
  omega

/-- Case 1: West leads. Some lead (the normal lead) secures `F (n+1) H_Greedy` against every
legal reply. -/
theorem leadG (hd : d ∈ deals (n + 1)) :
    ∃ i : Int, 1 ≤ i ∧ i ≤ n + 1 ∧ ∀ j : Int, 1 ≤ j → j ≤ n + 1 → Legal n d i j →
      ∀ d', IsDel n d d' i j → F (n + 1) (HGreedy (n + 1) d) ≤ payDG n d d' i j := by
  by_cases hN : A (n + 1) d 1 (n + 1) = 1
  · exact ⟨1, le_rfl, by omega, fun j hj1 hj2 _ d' hdel => leadG_high hd hN hj1 hj2 hdel⟩
  · have hN' : A (n + 1) d 1 (n + 1) = -1 := by
      rcases A_pm hd (i := 1) (j := (n + 1 : Nat)) le_rfl (by omega) (by omega) le_rfl with h | h
      · push_cast at h; exact absurd h hN
      · push_cast at h; exact h
    obtain ⟨i, j, hi1, hi2, hj1, hj2, M1, M2⟩ := P82.exists_normal hd hN'
    exact ⟨i, hi1, hi2, fun j' hj'1 hj'2 hL d' hdel =>
      leadG_normal hd hN' hi1 hi2 hj1 hj2 M1 M2 hL hdel⟩

/-- Cases 2 and 3, West can beat East's lead `E_j`: he plays his cheapest winning card `i`
(`hi`, `hmin`). Then West's payoff is at least `G (n+1) H_Greedy`. -/
theorem secondG_win (hd : d ∈ deals (n + 1)) {j i : Int}
    (hi : A (n + 1) d i j = 1)
    (hmin : ∀ p : Int, 1 ≤ p → p < i → A (n + 1) d p j = -1) {d' : List Bool}
    (hdel : IsDel n d d' i j) : G (n + 1) (HGreedy (n + 1) d) ≤ payDG n d d' i j := by
  have hb := Hbars_bounds hd
  have hG1 := Hlo_le_HG hd
  have hG2 := HG_le_Hhi hd
  have hlh := Hlo_le_Hhi hd
  push_cast at hb
  have hd'1 := Hlo_le_HG hdel.mem'
  have hd'2 := (Hbars_bounds hdel.mem').1
  set h := HGreedy (n + 1) d with hh
  have c1 : h - 1 ≤ HGreedy n d' := by
    by_cases hlow : h - 1 ≤ -(n : Int)
    · omega
    by_cases hn : h - 1 = n
    · have hT := T_pos_of_le_HG hd (le_refl h) (by omega)
      rw [hn, show (n : Int) = ((n + 1 : Nat) : Int) - 1 by push_cast; ring, T_top (by omega)] at hT
      have hbA := A_bounds (n + 1) d 1 ((n + 1 : Nat) : Int)
      have hN : A (n + 1) d 1 (n + 1) = 1 := by push_cast at hT hbA ⊢; omega
      have := P82.HLall hN hdel
      omega
    · have hT := T_pos_of_le_HG hd (le_refl h) (by omega)
      have := P82.TC3 hd hdel hi hmin (k := h - 1) (by omega) (by omega)
      exact le_HG_of_T_nonneg hdel.mem' (by omega) (by omega) (by omega)
  have c2 : ((n : Int) + 1 + h) % 2 = 1 → h ≤ HGreedy n d' := by
    intro hpar
    by_cases hlow : h ≤ -(n : Int)
    · omega
    by_cases h0 : h ≤ 0
    · have hT := T_nonneg_of_le_HG hd (le_refl h) h0 (by push_cast; omega)
      have h3 := P82.TC3 hd hdel hi hmin (k := h) (by omega) (by omega)
      have p1 := T_parity hdel.mem' (k := h) (by omega) (by omega)
      have p2 := T_parity hd (k := h) (by push_cast; omega) (by push_cast; omega)
      push_cast at p2
      exact le_HG_of_T_nonneg hdel.mem' (by omega) (by omega) (by omega)
    · have hT := T_pos_of_le_HG hd (le_refl h) (by push_cast; omega)
      have h3 := P82.TC3 hd hdel hi hmin (k := h - 1) (by omega) (by omega)
      have p1 := T_parity hdel.mem' (k := h - 1) (by omega) (by omega)
      exact le_HG_of_T_pos hdel.mem' (by omega) (by omega) (by omega)
  unfold payDG G F
  simp only [hi, ↓reduceIte]
  have := c1; have := c2
  omega

/-- Cases 2 and 3, West cannot beat East's lead `E_j`: he plays his smallest card. Then West's
payoff is at least `G (n+1) H_Greedy`. -/
theorem secondG_lose (hd : d ∈ deals (n + 1)) {j : Int} (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1)
    (hcol' : A (n + 1) d (n + 1) j = -1) {d' : List Bool} (hdel : IsDel n d d' 1 j) :
    G (n + 1) (HGreedy (n + 1) d) ≤ payDG n d d' 1 j := by
  have hb := Hbars_bounds hd
  have hG1 := Hlo_le_HG hd
  have hG2 := HG_le_Hhi hd
  have hlh := Hlo_le_Hhi hd
  push_cast at hb
  have hw : ¬ A (n + 1) d 1 j = 1 := by
    intro h
    have : A (n + 1) d (n + 1) j = 1 :=
      A_mono hd (i := 1) (j := j) (i' := (n + 1 : Nat)) (j' := j) le_rfl (by omega) le_rfl hj1
        le_rfl (by omega) h
    omega
  have hd'1 := Hlo_le_HG hdel.mem'
  have hd'2 := (Hbars_bounds hdel.mem').1
  set h := HGreedy (n + 1) d with hh
  -- the upper bar of the deal is at most `n - 1`
  have hhi : Hhi (n + 1) d ≤ n - 1 := by
    by_cases hn0 : n = 0
    · subst hn0
      have hj : j = 1 := by omega
      subst hj
      have := (Hhi_eq_neg_n_iff hd (n := 1) (by omega)).2 (by simpa using hcol')
      simp at this ⊢; omega
    · have h1 := P82.TC2 hd hdel hcol' (k := n) (by omega) (by omega)
      rw [T_out (n := n) (d := d') (k := n) (Or.inl le_rfl)] at h1
      exact Hhi_le_of_T_nonpos hd (k := n - 1) (by push_cast; omega) (by push_cast; omega) h1
  have hhn : h ≤ n - 1 := by omega
  have TC := fun k (hk1 : -(n : Int) ≤ k) (hk2 : k ≤ n) =>
    P82.TC2 hd hdel hcol' (k := k) hk1 hk2
  have b1 : h ≤ HGreedy n d' := by
    by_cases hlow : h ≤ -(n : Int)
    · omega
    · have hT := T_pos_of_le_HG hd (le_refl h) (by push_cast; omega)
      have := TC h (by omega) (by omega)
      exact le_HG_of_T_nonneg hdel.mem' (by omega) (by omega) (by omega)
  have b2 : h ≤ n - 2 → h + 1 ≤ HGreedy n d' := by
    intro hh2
    by_cases hlow : h + 1 ≤ -(n : Int)
    · omega
    by_cases h0 : h + 1 ≤ 0
    · have hT := T_nonneg_of_le_HG hd (le_refl h) (by omega) (by push_cast; omega)
      have := TC (h + 1) (by omega) (by omega)
      rw [Int.add_sub_cancel] at this
      exact le_HG_of_T_nonneg hdel.mem' (by omega) (by omega) (by omega)
    · have hT := T_pos_of_le_HG hd (le_refl h) (by push_cast; omega)
      have := TC h (by omega) (by omega)
      exact le_HG_of_T_pos hdel.mem' (by omega) (by omega) (by rw [Int.add_sub_cancel]; omega)
  unfold payDG G F
  simp only [hw, ↓reduceIte]
  have := b1; have := b2
  omega

/-- Cases 2 and 3: East leads. West's normal reply (the cheapest winning card, else his
smallest card) secures `G (n+1) H_Greedy`; it is always a legal reply. -/
theorem secondG (hd : d ∈ deals (n + 1)) :
    ∀ j : Int, 1 ≤ j → j ≤ n + 1 → ∃ i : Int, 1 ≤ i ∧ i ≤ n + 1 ∧
      (A (n + 1) d i j = 1 ∨ A (n + 1) d (n + 1) j = -1) ∧
      ∀ d', IsDel n d d' i j → G (n + 1) (HGreedy (n + 1) d) ≤ payDG n d d' i j := by
  intro j hj1 hj2
  by_cases hcol : A (n + 1) d (n + 1) j = 1
  · obtain ⟨i, hi1, hi2, hi, hmin⟩ := P82.exists_first hd hj1 hj2 hcol
    exact ⟨i, hi1, hi2, Or.inl hi, fun d' hdel => secondG_win hd hi hmin hdel⟩
  · have hcol' : A (n + 1) d (n + 1) j = -1 := by
      rcases A_pm hd (i := (n + 1 : Nat)) (j := j) (by omega) le_rfl hj1 hj2 with h | h
      · push_cast at h; exact absurd h hcol
      · push_cast at h; exact h
    exact ⟨1, le_rfl, by omega, Or.inr hcol', fun d' hdel => secondG_lose hd hj1 hj2 hcol' hdel⟩

/-! ## The induction -/

/-- `ValueG n`: Theorem 6.1 (West on lead) holds for every deal of size `n`. -/
def ValueG (n : Nat) : Prop :=
  ∀ d ∈ deals n, VG n (leaderHand d) (followerHand d) = F n (HGreedy n d)

theorem valueG_zero : ValueG 0 := by
  intro d hd
  have : d = [] := List.eq_nil_of_length_eq_zero (by simpa using (mem_deals.1 hd).1)
  subst this
  have h : HGreedy 0 [] = 0 := by decide
  rw [h]
  rfl

/-- West's payoff in the swapped deal is minus West's payoff in the original. -/
theorem payDG_map_not {d' : List Bool} {i j : Int} (h : IsDel n d d' i j) :
    payDG n (d.map not) (d'.map not) j i = -payDG n d d' i j := by
  unfold payDG
  rw [A_map_not h.mem, HG_map_not h.mem']
  have hi1 := h.i1; have hi2 := h.i2; have hj1 := h.j1; have hj2 := h.j2
  rcases A_pm h.mem (i := i) (j := j) hi1 (by omega) hj1 (by omega) with e | e <;>
    rw [e] <;> simp <;> ring

theorem payVG_eq (ih : ValueG n) (hd : d ∈ deals (n + 1)) {i j : Int} (hi1 : 1 ≤ i)
    (hi2 : i ≤ n + 1) (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) :
    payVG n d i j = payDG n d (sub d i j) i j := by
  have hs := isDel_sub hd hi1 hi2 hj1 hj2
  have e1 := ih _ hs.mem'
  have e2 := ih _ (map_not_mem_deals hs.mem')
  rw [leaderHand_map_not, followerHand_map_not, HG_map_not hs.mem'] at e2
  unfold payVG payDG
  rw [e1, e2]

theorem valueG_succ (ih : ValueG n) : ValueG (n + 1) := by
  intro d hd
  apply le_antisymm
  · apply VG_le hd
    intro i hi1 hi2
    obtain ⟨j, hj1, hj2, hjl, hj⟩ := secondG (map_not_mem_deals hd) i hi1 hi2
    refine ⟨j, hj1, hj2, ?_, ?_⟩
    · rcases hjl with h | h
      · rw [A_map_not hd] at h
        left; omega
      · rw [A_map_not hd] at h
        right; omega
    · have hs := isDel_sub hd hi1 hi2 hj1 hj2
      have key := hj _ (isDel_map_not hs)
      rw [HG_map_not hd, payDG_map_not hs] at key
      rw [payVG_eq ih hd hi1 hi2 hj1 hj2]
      unfold G at key
      rw [neg_neg] at key
      omega
  · apply VG_ge hd
    obtain ⟨i, hi1, hi2, hi⟩ := leadG hd
    exact ⟨i, hi1, hi2, fun j hj1 hj2 hL => by
      rw [payVG_eq ih hd hi1 hi2 hj1 hj2]
      exact hi j hj1 hj2 hL _ (isDel_sub hd hi1 hi2 hj1 hj2)⟩

theorem valueG : ∀ n, ValueG n
  | 0 => valueG_zero
  | n + 1 => valueG_succ (valueG n)

/-! ## Theorems 6.1 and 6.2 -/

/-- **Theorem 6.1** (Wästlund, p. 8), West on lead.  In Greedy Whist the number of tricks West
gets under optimal play is `⌊(n + H_Greedy)/2⌋` when he has the lead. Scores are
`West's tricks − East's tricks`, so West's tricks `t` satisfy `score = 2t − n`. -/
theorem greedy_value_lead {n : Nat} {d : List Bool} (hd : d ∈ deals n) :
    VG n (leaderHand d) (followerHand d) = 2 * ((n + HGreedy n d) / 2) - n :=
  valueG n d hd

/-- **Theorem 6.1** (Wästlund, p. 8), East on lead: West gets `⌈(n + H_Greedy)/2⌉` tricks.
(`VG n E W` is East's score as leader, so West's score is its negative.) -/
theorem greedy_value_east_leads {n : Nat} {d : List Bool} (hd : d ∈ deals n) :
    VG n (followerHand d) (leaderHand d) = -(2 * ((n + HGreedy n d + 1) / 2) - n) := by
  have e2 := valueG n _ (map_not_mem_deals hd)
  rw [leaderHand_map_not, followerHand_map_not, HG_map_not hd] at e2
  rw [e2]; unfold F; omega

/-- **Theorem 6.1** in the paper's words: West's number of tricks `(n + score)/2` is
`⌊(n + H_Greedy)/2⌋` with the lead and `⌈(n + H_Greedy)/2⌉ = ⌊(n + H_Greedy + 1)/2⌋` when East
leads. -/
theorem greedy_tricks {n : Nat} {d : List Bool} (hd : d ∈ deals n) :
    ((n : Int) + VG n (leaderHand d) (followerHand d)) / 2 = ((n : Int) + HGreedy n d) / 2 ∧
    ((n : Int) - VG n (followerHand d) (leaderHand d)) / 2 = ((n : Int) + HGreedy n d + 1) / 2 := by
  rw [greedy_value_lead hd, greedy_value_east_leads hd]
  omega

theorem HGreedy_ne_zero_of_odd {n : Nat} {d : List Bool} (hd : d ∈ deals n) (hn : n % 2 = 1) :
    HGreedy n d ≠ 0 := by
  intro h0
  have hlh := Hlo_le_Hhi hd
  unfold HGreedy at h0
  have hlo : Hlo n d = 0 ∧ Hhi n d = 0 := by split_ifs at h0 <;> omega
  have h1 := T_Hlo_eq_zero hd (by omega) (by omega) (by omega)
  have h2 := T_parity hd (k := 0) (by omega) (by omega)
  rw [hlo.1] at h1
  omega

/-- **Theorem 6.2** (Wästlund, p. 10). In Greedy Whist with `n = 2k + 1`, the same player takes
the majority of the tricks whoever is on lead: West gets at least `k + 1` tricks on lead iff he
does when East leads; hence it is impossible that each player takes `k + 1` tricks when the
other is on lead. -/
theorem greedy_majority (k : Nat) {d : List Bool} (hd : d ∈ deals (2 * k + 1)) :
    ((k : Int) + 1 ≤ (((2 * k + 1 : Nat) : Int) + VG (2 * k + 1) (leaderHand d) (followerHand d)) / 2 ↔
      (k : Int) + 1 ≤ (((2 * k + 1 : Nat) : Int) - VG (2 * k + 1) (followerHand d) (leaderHand d)) / 2) ∧
    ¬ ((k : Int) + 1 ≤ (((2 * k + 1 : Nat) : Int) - VG (2 * k + 1) (followerHand d) (leaderHand d)) / 2 ∧
      (k : Int) + 1 ≤ (((2 * k + 1 : Nat) : Int) - VG (2 * k + 1) (leaderHand d) (followerHand d)) / 2) := by
  have hne := HGreedy_ne_zero_of_odd hd (by omega)
  rw [greedy_value_lead hd, greedy_value_east_leads hd]
  push_cast
  omega

/-! ## The normal strategy is optimal (one step)

The proof of `valueG` shows that Wästlund's normal moves attain the value of every position:
against *every* legal reply (resp. lead), the normal lead (resp. reply) gives West at least the
value of the game, where the continuation is played optimally (`payVG` uses `VG` of the
remaining deal, with the right player on lead). By the symmetry `d ↦ d.map not` the same holds
for East. -/

/-- The normal lead is optimal: `A_{i,j} = −1` with `j − i` minimal; every legal reply leaves
West at least `VG`, the value of the game. (If all West's cards are high, any lead is normal,
see `greedy_normal_lead_high`.) -/
theorem greedy_normal_lead (hd : d ∈ deals (n + 1)) (hN' : A (n + 1) d 1 (n + 1) = -1)
    {i j j' : Int} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) (hj1 : 1 ≤ j) (hj2 : j ≤ (n : Int) + 1)
    (M1 : A (n + 1) d i j = -1)
    (M2 : ∀ p q : Int, 1 ≤ p → p ≤ (n : Int) + 1 → 1 ≤ q → q ≤ (n : Int) + 1 →
      q - p < j - i → A (n + 1) d p q = 1)
    (hj'1 : 1 ≤ j') (hj'2 : j' ≤ n + 1) (hL : Legal n d i j') :
    VG (n + 1) (leaderHand d) (followerHand d) ≤ payVG n d i j' := by
  rw [valueG (n + 1) d hd, payVG_eq (valueG n) hd hi1 hi2 hj'1 hj'2]
  exact leadG_normal hd hN' hi1 hi2 hj1 hj2 M1 M2 hL (isDel_sub hd hi1 hi2 hj'1 hj'2)

theorem greedy_normal_lead_high (hd : d ∈ deals (n + 1)) (hN : A (n + 1) d 1 (n + 1) = 1)
    {j : Int} (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) :
    VG (n + 1) (leaderHand d) (followerHand d) ≤ payVG n d 1 j := by
  rw [valueG (n + 1) d hd, payVG_eq (valueG n) hd le_rfl (by omega) hj1 hj2]
  exact leadG_high hd hN hj1 hj2 (isDel_sub hd le_rfl (by omega) hj1 hj2)

/-- The normal reply is optimal when West can beat East's card `E_j`: the cheapest winning
card leaves West at least `−VG` of the game with East on lead. -/
theorem greedy_normal_reply_win (hd : d ∈ deals (n + 1)) {j i : Int} (hi1 : 1 ≤ i)
    (hi2 : i ≤ n + 1) (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) (hi : A (n + 1) d i j = 1)
    (hmin : ∀ p : Int, 1 ≤ p → p < i → A (n + 1) d p j = -1) :
    -VG (n + 1) (followerHand d) (leaderHand d) ≤ payVG n d i j := by
  have e := greedy_value_east_leads hd
  rw [payVG_eq (valueG n) hd hi1 hi2 hj1 hj2]
  have := secondG_win hd hi hmin (isDel_sub hd hi1 hi2 hj1 hj2)
  unfold G F at this
  push_cast at e this
  omega

/-- The normal reply is optimal when West cannot beat `E_j`: his smallest card. -/
theorem greedy_normal_reply_lose (hd : d ∈ deals (n + 1)) {j : Int} (hj1 : 1 ≤ j)
    (hj2 : j ≤ n + 1) (hcol : A (n + 1) d (n + 1) j = -1) :
    -VG (n + 1) (followerHand d) (leaderHand d) ≤ payVG n d 1 j := by
  have e := greedy_value_east_leads hd
  rw [payVG_eq (valueG n) hd le_rfl (by omega) hj1 hj2]
  have := secondG_lose hd hj1 hj2 hcol (isDel_sub hd le_rfl (by omega) hj1 hj2)
  unfold G F at this
  push_cast at e this
  omega

end Greedy
end Paper
end Whist
