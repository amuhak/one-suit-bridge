import Whist.Median
import Whist.WastlundCheck

/-!
# L2 and the decomposition (★) (`proof/limit.md` §1, §3)

Notation, for a deal `d` of size `n`:
* `aceW n d = a = 1[West holds the ace]` (`0` if East does);
* `zeroCase n d` (**Z**): `T_k = 0` for some `k ∈ [m, M]` (`Whist/Median.lean`);
* `exc n d` (**Exc**): not **Z**, and Theorem 9.1's exceptional branch fires (East ace and
  `H = H̄`, or West ace and `H = H̲`);
* `gc n d = 1[n + 𝐇 + a odd]`, the generic cost;
* `oddH n d = 1[n + H odd]`, the cost of the lead.

**Lemma 2** (`H_generic`, `H_zero`, `exc_east`, `exc_west`) and the counting form of (★)
(`star_count`, `star_identity`) are statements about Wästlund's `H` as defined in
`Whist/Wastlund.lean`; they do not use `WastlundHyp`. The hypothesis enters only to identify
the cost of the lead with `oddH` (`dealSum_eq_neg_count_oddH`).
-/

namespace Whist

/-- `a = 1[West holds the ace]`. -/
def aceW (n : Nat) (d : List Bool) : Int := if eastAce n d then 0 else 1

/-- **Exc**: not **Z**, and Theorem 9.1's exceptional branch fires. -/
def exc (n : Nat) (d : List Bool) : Bool :=
  !zeroCase n d && (if eastAce n d then H n d == Hhi n d else H n d == Hlo n d)

/-- `gc = 1[n + 𝐇 + a odd]`, the generic cost. -/
def gc (n : Nat) (d : List Bool) : Bool := (n + median n d + aceW n d) % 2 == 1

/-- `1[n + H odd]`: by Theorem 8.1, the lead costs a trick exactly on these deals. -/
def oddH (n : Nat) (d : List Bool) : Bool := (n + H n d) % 2 == 1

/-- `#{d ∈ deals n : p d}`. -/
def dealCount (n : Nat) (p : List Bool → Bool) : Nat := ((deals n).filter p).length

/-! ## Lemma 2 -/

section Deal

variable {n : Nat} {d : List Bool}

theorem H_mem (n : Nat) (d : List Bool) : H n d = Hlo n d ∨ H n d = Hhi n d := by
  unfold H; split_ifs <;> simp

theorem aceW_cases (n : Nat) (d : List Bool) : aceW n d = 0 ∨ aceW n d = 1 := by
  unfold aceW; split <;> simp

/-- **Lemma 2 (1).** Generic deals: `H = 𝐇 + a`. -/
theorem H_generic (hd : d ∈ deals n) (hz : zeroCase n d = false) (he : exc n d = false) :
    H n d = median n d + aceW n d := by
  rcases Hbars_cases hd with ⟨hz', -⟩ | ⟨-, hb, -⟩
  · rw [hz] at hz'; exact absurd hz' Bool.false_ne_true
  have hlo : Hlo n d = median n d := by simp [Hlo, hb]
  have hhi : Hhi n d = median n d + 1 := by simp [Hhi, hb]
  simp only [exc, hz, Bool.not_false, Bool.true_and] at he
  unfold aceW
  rcases H_mem n d with h | h <;> cases hE : eastAce n d <;> simp only [hE] at he ⊢ <;>
    simp [h, hlo, hhi] at he ⊢

/-- On **Exc**, `H = 𝐇 + 1 − a`: the exception flips the generic choice. -/
theorem H_exc (hd : d ∈ deals n) (he : exc n d = true) :
    H n d = median n d + 1 - aceW n d := by
  simp only [exc, Bool.and_eq_true, Bool.not_eq_true'] at he
  obtain ⟨hz, he⟩ := he
  rcases Hbars_cases hd with ⟨hz', -⟩ | ⟨-, hb, -⟩
  · rw [hz] at hz'; exact absurd hz' Bool.false_ne_true
  have hlo : Hlo n d = median n d := by simp [Hlo, hb]
  have hhi : Hhi n d = median n d + 1 := by simp [Hhi, hb]
  unfold aceW
  cases hE : eastAce n d
  · simp only [hE, Bool.false_eq_true, ite_false, beq_iff_eq] at he ⊢
    rw [he, hlo]; ring
  · simp only [hE, ite_true, beq_iff_eq] at he ⊢
    rw [he, hhi]; ring

/-- **Lemma 2 (2).** On **Z**: `H = 𝐇` and `n + H` is even. -/
theorem H_zero (hd : d ∈ deals n) (hz : zeroCase n d = true) :
    H n d = median n d ∧ (n + H n d) % 2 = 0 := by
  rcases Hbars_cases hd with ⟨-, hb, h0⟩ | ⟨hz', -⟩
  · have hlo : Hlo n d = median n d := by simp [Hlo, hb]
    have hhi : Hhi n d = median n d := by simp [Hhi, hb]
    have hH : H n d = median n d := by unfold H; rw [ite_eq_left (by rw [hlo, hhi])]; exact hlo
    refine ⟨hH, ?_⟩
    rw [hH]; unfold Tp at h0; omega
  · rw [hz] at hz'; exact absurd hz' (by simp)

/-! Splitting diagonal sums. -/

theorem sumFrom_ends (f : Int → Int) (c : Nat) (hc : 2 ≤ c) :
    sumFrom f 1 c = f 1 + sumFrom f 2 (c - 2) + f c := by
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
  have h1 : sumFrom f 1 (c + 2) = f 1 + sumFrom f 2 (c + 1) := by
    rw [show c + 2 = (c + 1) + 1 from rfl, sumFrom]; norm_num
  have h2 : sumFrom f 2 (c + 1) = sumFrom f 2 c + f (2 + c) := by
    rw [sumFrom_add, sumFrom_one]
  rw [h1, h2, show c + 2 - 2 = c by omega]
  push_cast
  rw [show (2 : Int) + c = c + 2 by ring]
  ring

/-- For `0 ≤ k < n`, `T_k = Σ_{i=1}^{n−k} A_{i,i+k}`. -/
theorem T_of_nonneg {k : Int} (hk : 0 ≤ k) (hkn : k < n) :
    T n d k = sumFrom (fun i => A n d i (i + k)) 1 (n - k).toNat := by
  unfold T isum
  rw [show ((n : Int) + 1 - 1).toNat = (n - k).toNat + k.toNat by omega, sumFrom_add,
    sumFrom_eq_zero (c := k.toNat), add_zero]
  intro i h1 _
  unfold A; rw [ite_eq_right (by omega)]

/-- For `−n < k ≤ 0`, `T_k = Σ_{j=1}^{n+k} A_{j−k,j}`. -/
theorem T_of_nonpos {k : Int} (hk : k ≤ 0) (hkn : -(n : Int) < k) :
    T n d k = sumFrom (fun j => A n d (j - k) j) 1 (n + k).toNat := by
  unfold T isum
  rw [show ((n : Int) + 1 - 1).toNat = (-k).toNat + (n + k).toNat by omega, sumFrom_add,
    sumFrom_eq_zero (c := (-k).toNat), zero_add,
    show (1 : Int) + ((-k).toNat : Nat) = 1 + (-k) by omega, sumFrom_shift]
  · apply sumFrom_congr
    intro j _ _
    rw [show j + -k + k = j by ring, show j + -k = j - k by ring]
  · intro i _ h2
    unfold A; rw [ite_eq_right (by omega)]

/-- **Lemma 2 (3), East ace.** On **Exc** with East holding the ace,
`T_{𝐇+1} ∈ {−1, −2}`. -/
theorem exc_east (hd : d ∈ deals n) (he : exc n d = true) (hE : eastAce n d = true) :
    Tp n d (median n d + 1) = -1 ∨ Tp n d (median n d + 1) = -2 := by
  simp only [exc, Bool.and_eq_true, Bool.not_eq_true', hE, ite_true, beq_iff_eq] at he
  obtain ⟨hz, hH⟩ := he
  rcases Hbars_cases hd with ⟨hz', -⟩ | ⟨-, hb, hm, hM, hlt, hpos, hneg⟩
  · rw [hz] at hz'; exact absurd hz' Bool.false_ne_true
  have hlo : Hlo n d = median n d := by simp [Hlo, hb]
  have hhi : Hhi n d = median n d + 1 := by simp [Hhi, hb]
  have hne : Hlo n d ≠ Hhi n d := by rw [hlo, hhi]; omega
  -- `H = H̄` forces conditions E1 and E2.
  have hc : (condE1 n d && condE2 n d && condE3 n d) = true := by
    by_contra hc
    unfold H at hH
    rw [ite_eq_right hne, ite_eq_left hE, ite_eq_right hc] at hH
    exact hne hH
  simp only [Bool.and_eq_true, condE1, condE2, decide_eq_true_eq] at hc
  obtain ⟨⟨c1, c2⟩, -⟩ := hc
  rw [hhi] at c1 c2
  obtain ⟨s1, s2, -, -⟩ := median_spec (n := n) hd
  have hwE : wCard d n < eCard d n := by simpa [eastAce] using hE
  have hn : 1 ≤ n := by have := pathMin_nonpos d; have := pathMax_nonneg d; omega
  set h := median n d + 1 with hh
  have hT := T_eq_Tp (k := h) hd (by omega) (by omega)
  rw [T_of_nonneg (by omega) (by omega)] at hT
  -- the last entry of the diagonal is `A_{n−h,n} = −1`
  have hlast : A n d (n - h) n = -1 :=
    A_eq_neg_one (by omega) (by omega) (by omega) le_rfl
      (lt_of_le_of_lt (wCard_le hd (by omega) (by omega) le_rfl) hwE)
  rcases Nat.lt_or_ge (n - h).toNat 2 with hc | hc
  · -- the diagonal has one entry, `A_{1,n}`
    rw [show (n - h).toNat = 1 by omega, sumFrom_one, show (1 : Int) + h = n by omega] at hT
    rw [show (1 : Int) = n - h by omega] at hT
    left; rw [← hT, hlast]
  · rw [sumFrom_ends _ _ hc] at hT
    have hmid : sumFrom (fun i => A n d i (i + h)) 2 ((n - h).toNat - 2) =
        isum 2 (n - 1 - h) fun i => A n d i (i + h) := by
      unfold isum; congr 1; omega
    rw [hmid, show (((n - h).toNat : Nat) : Int) = n - h by omega,
      show (n : Int) - h + h = n by ring, hlast] at hT
    have := (A_bounds n d 1 (1 + h)).1
    omega

/-- **Lemma 2 (3), West ace.** On **Exc** with West holding the ace, `T_𝐇 ∈ {1, 2}`. -/
theorem exc_west (hd : d ∈ deals n) (he : exc n d = true) (hE : eastAce n d = false) :
    Tp n d (median n d) = 1 ∨ Tp n d (median n d) = 2 := by
  simp only [exc, Bool.and_eq_true, Bool.not_eq_true', hE, Bool.false_eq_true, ite_false,
    beq_iff_eq] at he
  obtain ⟨hz, hH⟩ := he
  rcases Hbars_cases hd with ⟨hz', -⟩ | ⟨-, hb, hm, hM, hlt, hpos, hneg⟩
  · rw [hz] at hz'; exact absurd hz' Bool.false_ne_true
  have hlo : Hlo n d = median n d := by simp [Hlo, hb]
  have hhi : Hhi n d = median n d + 1 := by simp [Hhi, hb]
  have hne : Hlo n d ≠ Hhi n d := by rw [hlo, hhi]; omega
  -- `H = H̲` forces conditions W1 and W2.
  have hc : (condW1 n d && condW2 n d && condW3 n d) = true := by
    by_contra hc
    unfold H at hH
    rw [ite_eq_right hne, ite_eq_right (by simp [hE]), ite_eq_right hc] at hH
    exact hne hH.symm
  simp only [Bool.and_eq_true, condW1, condW2, decide_eq_true_eq] at hc
  obtain ⟨⟨c1, c2⟩, -⟩ := hc
  rw [hlo] at c1 c2
  obtain ⟨s1, s2, -, -⟩ := median_spec (n := n) hd
  have hn : 1 ≤ n := by omega
  -- West holds the ace: `E_n < W_n`
  have hwE : eCard d n < wCard d n := by
    have h1 : ¬ wCard d n < eCard d n := by simpa [eastAce] using hE
    have h2 := wCard_ne_eCard hd (i := n) (j := n) (by omega) le_rfl (by omega) le_rfl
    omega
  set l := median n d with hl
  have hT := T_eq_Tp (k := l) hd (by omega) (by omega)
  rw [T_of_nonpos (by omega) (by omega)] at hT
  -- the last entry of the diagonal is `A_{n,n+l} = 1`
  have hlast : A n d n (n + l) = 1 :=
    A_eq_one (by omega) le_rfl (by omega) (by omega)
      (lt_of_le_of_lt (eCard_le hd (by omega) (by omega) le_rfl) hwE)
  rcases Nat.lt_or_ge (n + l).toNat 2 with hc | hc
  · -- the diagonal has one entry, `A_{n,1}`
    rw [show (n + l).toNat = 1 by omega, sumFrom_one] at hT
    rw [show (1 : Int) - l = n by omega, show (1 : Int) = n + l by omega, hlast] at hT
    left; exact hT.symm
  · rw [sumFrom_ends _ _ hc] at hT
    have hmid : sumFrom (fun j => A n d (j - l) j) 2 ((n + l).toNat - 2) =
        isum 2 (n - 1 + l) fun j => A n d (j - l) j := by
      unfold isum; congr 1; omega
    rw [hmid, show (((n + l).toNat : Nat) : Int) = n + l by omega,
      show (n : Int) + l - l = n by ring, hlast] at hT
    have := (A_bounds n d (1 - l) 1).2
    omega

/-! ## (★), one deal at a time -/

/-- (★) at one deal:
`1[n+H odd] = gc − 1[Z, a=1] − 1[Exc, gc=1] + 1[Exc, gc=0]`. -/
theorem star_pointwise (hd : d ∈ deals n) :
    (if oddH n d then 1 else 0 : Int) =
      (if gc n d then 1 else 0) - (if zeroCase n d && aceW n d == 1 then 1 else 0)
      - (if exc n d && gc n d then 1 else 0) + (if exc n d && !gc n d then 1 else 0) := by
  have ha := aceW_cases n d
  cases hz : zeroCase n d
  · cases he : exc n d
    · have hH := H_generic hd hz he
      simp only [oddH, gc, hH, Bool.false_and, Bool.false_eq_true, ite_false, beq_iff_eq]
      split_ifs <;> omega
    · have hH := H_exc hd he
      simp only [oddH, gc, hH, Bool.false_and, Bool.true_and, beq_iff_eq,
        Bool.not_eq_true']
      split_ifs <;> simp_all <;> omega
  · have he : exc n d = false := by simp [exc, hz]
    obtain ⟨hH, hev⟩ := H_zero hd hz
    simp only [oddH, gc, he, Bool.false_and, Bool.true_and, beq_iff_eq]
    rw [hH] at hev ⊢
    split_ifs <;> omega

end Deal

/-! ## (★) as identities between counts -/

theorem filter_length_combo {α : Type} {p q r s t : α → Bool} : ∀ {l : List α},
    (∀ x ∈ l, (if p x then 1 else 0 : Int) =
      (if q x then 1 else 0) - (if r x then 1 else 0) - (if s x then 1 else 0)
        + (if t x then 1 else 0)) →
    ((l.filter p).length : Int) =
      (l.filter q).length - (l.filter r).length - (l.filter s).length + (l.filter t).length
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have ih := filter_length_combo (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;> cases hs : s x <;>
      cases ht : t x <;> simp [hp, hq, hr, hs, ht] at hx ⊢ <;> omega

/-- **(★), counting form.**
`#{n + H odd} = #{gc = 1} − #{Z, a = 1} − #{Exc, gc = 1} + #{Exc, gc = 0}`. -/
theorem star_count (n : Nat) :
    (dealCount n (oddH n) : Int) =
      dealCount n (gc n) - dealCount n (fun d => zeroCase n d && aceW n d == 1)
      - dealCount n (fun d => exc n d && gc n d) + dealCount n (fun d => exc n d && !gc n d) :=
  filter_length_combo fun _ hd => star_pointwise hd

theorem sum_sign {α : Type} (q : α → Bool) : ∀ l : List α,
    (l.map fun x => if q x then (-1 : Int) else 1).sum = l.length - 2 * (l.filter q).length
  | [] => by simp
  | x :: xs => by
    have := sum_sign q xs
    cases h : q x <;> simp [h, this] <;> omega

/-- `(−1)^{n+𝐇+a} = 1 − 2·gc`. -/
theorem negOnePow_eq (n : Nat) (d : List Bool) :
    ((n + median n d + aceW n d : Int).negOnePow : Int) = if gc n d then -1 else 1 := by
  unfold gc
  rcases Int.even_or_odd (n + median n d + aceW n d) with h | h
  · rw [Int.negOnePow_even _ h]
    have := Int.even_iff.1 h
    simp [this]
  · rw [Int.negOnePow_odd _ h]
    have := Int.odd_iff.1 h
    simp [this]

/-- **(★), multiplied out by `2·C(2n, n)`:**
`C − 2·#{n+H odd} = Σ_d (−1)^{n+𝐇+a} + 2·#{Z, a=1} + 2·(#{Exc, gc=1} − #{Exc, gc=0})`,
where `C = #deals`. Dividing by `2C` gives
`1/2 − P_n = ½E[(−1)^{n+𝐇+a}] + P(Z, a=1) + (P(Exc, gc=1) − P(Exc, gc=0))`. -/
theorem star_identity (n : Nat) :
    ((deals n).length : Int) - 2 * dealCount n (oddH n) =
      ((deals n).map fun d => ((n + median n d + aceW n d : Int).negOnePow : Int)).sum
      + 2 * dealCount n (fun d => zeroCase n d && aceW n d == 1)
      + 2 * ((dealCount n (fun d => exc n d && gc n d) : Int)
        - dealCount n (fun d => exc n d && !gc n d)) := by
  have hs : ((deals n).map fun d => ((n + median n d + aceW n d : Int).negOnePow : Int)) =
      (deals n).map fun d => if gc n d then (-1 : Int) else 1 :=
    List.map_congr_left fun d _ => negOnePow_eq n d
  rw [hs, sum_sign, star_count n]
  unfold dealCount
  omega

/-! ## Connection with the game, under Theorem 8.1 -/

/-- Under Theorem 8.1 at a deal, the lead costs a trick (`V(L,R) + V(R,L) = −2`) exactly when
`n + H` is odd. -/
theorem leadCost_iff_oddH {n : Nat} {d : List Bool} (h : HypAt n d) :
    (V n (leaderHand d) (followerHand d) + V n (followerHand d) (leaderHand d) == -2) =
      oddH n d := by
  obtain ⟨h1, h2⟩ := h
  rw [h1, h2, oddH, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  omega

/-- If Theorem 8.1 holds on every deal of size `n`, then
`Σ_deals V(L, Lᶜ) = −#{n + H odd}`, i.e. `S̄_n = −P_n` (L0). -/
theorem dealSum_eq_neg_count_oddH_of {n : Nat} (h : ∀ d ∈ deals n, HypAt n d) :
    dealSum n = -(dealCount n (oddH n) : Int) := by
  rw [averaging, dealCount, List.filter_congr fun d hd => leadCost_iff_oddH (h d hd)]

/-- **L0 under `WastlundHyp`:** `Σ_deals V(L, Lᶜ) = −#{n + H odd}`. -/
theorem dealSum_eq_neg_count_oddH (h : WastlundHyp) (n : Nat) :
    dealSum n = -(dealCount n (oddH n) : Int) :=
  dealSum_eq_neg_count_oddH_of (h n)

/-- **L0 + (★) under `WastlundHyp`:**
`Σ_deals V(L, Lᶜ) = −(#{gc=1} − #{Z, a=1} − #{Exc, gc=1} + #{Exc, gc=0})`. -/
theorem dealSum_decomposition (h : WastlundHyp) (n : Nat) :
    dealSum n = -((dealCount n (gc n) : Int) - dealCount n (fun d => zeroCase n d && aceW n d == 1)
      - dealCount n (fun d => exc n d && gc n d) + dealCount n (fun d => exc n d && !gc n d)) := by
  rw [dealSum_eq_neg_count_oddH h, star_count]

/-- The same, unconditionally, for `n ≤ 6` (where the hypothesis is kernel-checked). -/
theorem dealSum_decomposition_le_6 {n : Nat} (hn : n ≤ 6) :
    dealSum n = -((dealCount n (gc n) : Int) - dealCount n (fun d => zeroCase n d && aceW n d == 1)
      - dealCount n (fun d => exc n d && gc n d) + dealCount n (fun d => exc n d && !gc n d)) := by
  rw [dealSum_eq_neg_count_oddH_of (wastlundHyp_le_6 n hn), star_count]

end Whist
