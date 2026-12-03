import Whist.W91.Defs

/-!
# The game recursion in matrix-index form

`sub d i j` is the deal left after West's `i`-th and East's `j`-th lowest cards are played.
-/

namespace Whist
namespace W91

variable {n : Nat} {d : List Bool}

/-- The deal left after West's `i`-th and East's `j`-th lowest cards are played. -/
def sub (d : List Bool) (i j : Int) : List Bool := del2 (wCard d i) (eCard d j) 1 d

/-- West's actual score when the first trick is West's `i`-th card against East's `j`-th. -/
def payV (n : Nat) (d : List Bool) (i j : Int) : Int :=
  if A (n + 1) d i j = 1 then 1 + V n (leaderHand (sub d i j)) (followerHand (sub d i j))
  else -1 - V n (followerHand (sub d i j)) (leaderHand (sub d i j))

private theorem getD_eq' {l : List Nat} {k : Nat} (h : k < l.length) : l.getD k 0 = l[k] := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem getD_map_erase_getD {l : List Nat} (hl : l.Nodup) (f : Nat → Nat) {k p : Nat}
    (hk : k < l.length) (hp : p + 1 < l.length) :
    ((l.erase (l.getD k 0)).map f).getD p 0 = f (l.getD (if p < k then p else p + 1) 0) := by
  rw [getD_eq' hk, hl.erase_getElem k hk]
  have : p < ((l.eraseIdx k).map f).length := by
    simp [List.length_eraseIdx, hk]; omega
  rw [getD_eq' this, List.getElem_map, List.getElem_eraseIdx]
  by_cases h : p < k
  · simp only [h, ↓reduceDIte, ↓reduceIte]; rw [getD_eq']
  · simp only [h, ↓reduceDIte, ↓reduceIte]; rw [getD_eq']

private theorem getD_inj {l : List Nat} (hl : l.Nodup) {a b : Nat} (ha : a < l.length)
    (hb : b < l.length) (h : l.getD a 0 = l.getD b 0) : a = b := by
  rw [getD_eq' ha, getD_eq' hb] at h
  exact (List.Nodup.getElem_inj_iff hl).1 h

private theorem wCard_inj (hd : d ∈ deals n) {i i' : Int} (h1 : 1 ≤ i) (h2 : i ≤ n)
    (h1' : 1 ≤ i') (h2' : i' ≤ n) (h : wCard d i = wCard d i') : i = i' := by
  have hg := (good_of_mem_deals hd).1
  have hl := length_leaderHand hd
  have := getD_inj hg.nodupL (a := (i - 1).toNat) (b := (i' - 1).toNat) (by omega) (by omega) h
  omega

private theorem eCard_inj (hd : d ∈ deals n) {i i' : Int} (h1 : 1 ≤ i) (h2 : i ≤ n)
    (h1' : 1 ≤ i') (h2' : i' ≤ n) (h : eCard d i = eCard d i') : i = i' := by
  have hg := (good_of_mem_deals hd).1
  have hl := length_followerHand hd
  have := getD_inj hg.nodupR (a := (i - 1).toNat) (b := (i' - 1).toNat) (by omega) (by omega) h
  omega

private theorem wCard_sub (hd : d ∈ deals (n + 1)) {i j : Int} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1)
    (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) {p : Int} (hp1 : 1 ≤ p) (hp2 : p ≤ n) :
    wCard (sub d i j) p = shift (wCard d i) (eCard d j) (wCard d (if p < i then p else p + 1)) := by
  obtain ⟨_, hL, _⟩ := del2_facts hd (wCard_mem hd hi1 hi2) (eCard_mem hd hj1 hj2)
  have hg := (good_of_mem_deals hd).1
  have hl := length_leaderHand hd
  have := getD_map_erase_getD hg.nodupL (shift (wCard d i) (eCard d j))
    (k := (i - 1).toNat) (p := (p - 1).toNat) (by omega) (by omega)
  unfold wCard sub
  rw [hL]
  have e : (if (p - 1).toNat < (i - 1).toNat then (p - 1).toNat else (p - 1).toNat + 1)
      = ((if p < i then p else p + 1) - 1).toNat := by split_ifs <;> omega
  rw [e] at this
  exact this

private theorem eCard_sub (hd : d ∈ deals (n + 1)) {i j : Int} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1)
    (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) {p : Int} (hp1 : 1 ≤ p) (hp2 : p ≤ n) :
    eCard (sub d i j) p = shift (wCard d i) (eCard d j) (eCard d (if p < j then p else p + 1)) := by
  obtain ⟨_, _, hR⟩ := del2_facts hd (wCard_mem hd hi1 hi2) (eCard_mem hd hj1 hj2)
  have hg := (good_of_mem_deals hd).1
  have hl := length_followerHand hd
  have := getD_map_erase_getD hg.nodupR (shift (wCard d i) (eCard d j))
    (k := (j - 1).toNat) (p := (p - 1).toNat) (by omega) (by omega)
  unfold eCard sub
  rw [hR]
  have e : (if (p - 1).toNat < (j - 1).toNat then (p - 1).toNat else (p - 1).toNat + 1)
      = ((if p < j then p else p + 1) - 1).toNat := by split_ifs <;> omega
  rw [e] at this
  exact this

theorem isDel_sub (hd : d ∈ deals (n + 1)) {i j : Int} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1)
    (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) : IsDel n d (sub d i j) i j := by
  refine ⟨hd, (del2_facts hd (wCard_mem hd hi1 hi2) (eCard_mem hd hj1 hj2)).1,
    hi1, hi2, hj1, hj2, fun p q hp1 hp2 hq1 hq2 => ?_⟩
  set p' : Int := if p < i then p else p + 1 with hp'
  set q' : Int := if q < j then q else q + 1 with hq'
  have hp1' : 1 ≤ p' := by rw [hp']; split_ifs <;> omega
  have hp2' : p' ≤ n + 1 := by rw [hp']; split_ifs <;> omega
  have hq1' : 1 ≤ q' := by rw [hq']; split_ifs <;> omega
  have hq2' : q' ≤ n + 1 := by rw [hq']; split_ifs <;> omega
  have hpi : p' ≠ i := by rw [hp']; split_ifs <;> omega
  have hqj : q' ≠ j := by rw [hq']; split_ifs <;> omega
  have hW : wCard d p' ≠ wCard d i := fun h => hpi (wCard_inj hd hp1' hp2' hi1 hi2 h)
  have hE : eCard d q' ≠ eCard d j := fun h => hqj (eCard_inj hd hq1' hq2' hj1 hj2 h)
  have h1 : wCard d p' ≠ eCard d j := wCard_ne_eCard hd hp1' hp2' hj1 hj2
  have h2 : eCard d q' ≠ wCard d i := (wCard_ne_eCard hd hi1 hi2 hq1' hq2').symm
  have hij : wCard d i ≠ eCard d j := wCard_ne_eCard hd hi1 hi2 hj1 hj2
  have hpq : wCard d p' ≠ eCard d q' := wCard_ne_eCard hd hp1' hp2' hq1' hq2'
  have key : eCard (sub d i j) q < wCard (sub d i j) p ↔ eCard d q' < wCard d p' := by
    rw [wCard_sub hd hi1 hi2 hj1 hj2 hp1 hp2, eCard_sub hd hi1 hi2 hj1 hj2 hq1 hq2,
      ← hp', ← hq']
    constructor
    · intro h
      by_contra hc
      have hlt : wCard d p' < eCard d q' := by omega
      have := shift_lt hij hW h1 h2 hE hlt
      omega
    · exact shift_lt hij h2 hE hW h1
  have c1 : 1 ≤ p ∧ p ≤ (n : Int) ∧ 1 ≤ q ∧ q ≤ (n : Int) := ⟨hp1, hp2, hq1, hq2⟩
  have c2 : 1 ≤ p' ∧ p' ≤ ((n + 1 : Nat) : Int) ∧ 1 ≤ q' ∧ q' ≤ ((n + 1 : Nat) : Int) :=
    ⟨hp1', by omega, hq1', by omega⟩
  simp only [A, c1, c2, and_self, ite_true, key]

private theorem pay_eq_payV (hd : d ∈ deals (n + 1)) {i j : Int} (hi1 : 1 ≤ i)
    (hi2 : i ≤ n + 1) (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) :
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

theorem V_ge (hd : d ∈ deals (n + 1)) {x : Int}
    (h : ∃ i : Int, 1 ≤ i ∧ i ≤ n + 1 ∧ ∀ j : Int, 1 ≤ j → j ≤ n + 1 → x ≤ payV n d i j) :
    x ≤ V (n + 1) (leaderHand d) (followerHand d) := by
  obtain ⟨i, hi1, hi2, hx⟩ := h
  rw [V_succ]
  refine le_trans ?_ (le_maxOver (wCard_mem hd hi1 hi2))
  have hne : followerHand d ≠ [] := (good_of_mem_deals hd).1.ne_nil_right
  obtain ⟨b, hb, e⟩ := minOver_mem (f := fun b => pay n (leaderHand d) (followerHand d) (wCard d i) b) hne
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem hb
  rw [length_followerHand hd] at hj
  rw [e]
  have : (followerHand d).getD j 0 = eCard d ((j : Int) + 1) := by simp [eCard]
  rw [this, pay_eq_payV hd hi1 hi2 (by omega) (by omega)]
  exact hx _ (by omega) (by omega)

theorem V_le (hd : d ∈ deals (n + 1)) {x : Int}
    (h : ∀ i : Int, 1 ≤ i → i ≤ n + 1 → ∃ j : Int, 1 ≤ j ∧ j ≤ n + 1 ∧ payV n d i j ≤ x) :
    V (n + 1) (leaderHand d) (followerHand d) ≤ x := by
  rw [V_succ]
  have hne : leaderHand d ≠ [] := (good_of_mem_deals hd).1.ne_nil_left
  obtain ⟨a, ha, e⟩ := maxOver_mem
    (f := fun a => minOver (fun b => pay n (leaderHand d) (followerHand d) a b) (followerHand d)) hne
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem ha
  rw [length_leaderHand hd] at hi
  rw [e]
  have hw : (leaderHand d).getD i 0 = wCard d ((i : Int) + 1) := by simp [wCard]
  obtain ⟨j, hj1, hj2, hj⟩ := h ((i : Int) + 1) (by omega) (by omega)
  refine le_trans (minOver_le (eCard_mem hd hj1 hj2)) ?_
  rw [hw, pay_eq_payV hd (by omega) (by omega) hj1 hj2]
  exact hj

end W91
end Whist
