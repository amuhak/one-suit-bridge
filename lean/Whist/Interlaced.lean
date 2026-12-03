import Whist.LeadLemma

/-!
# Interlaced hands (report, Section 5)

With cards `1..2n`, let `E_n = V(evens, odds)` and `O_n = V(odds, evens)`. Then
`E_n = n mod 2` for every `n`, and `O_n = E_n − 2` for `n ≥ 1`.

We prove the statement for interlaced hands over any strictly increasing sequence of cards
`g 0 < g 1 < g 2 < …`: the follower holds the even positions `lo g n = [g 0, g 2, …]`, the
leader the odd positions `hi g n = [g 1, g 3, …]`. Deleting two adjacent positions (or the
first and the last) from such a position leaves another interlaced position over a new
increasing sequence, so no relabelling of `V` is needed.

* `odds_step`  : `O_{n+1} = −1 − E_n`. Every lead `g(2i)` is beaten by `g(2i+1)`; leading `g 0`
  forces the follower to win, and winning with `g 1` is best (`pay_win_mono`).
* `evens_step` : `min(1 + E_{n+1}, −1 − O_{n+1}) ≤ E_{n+2} ≤ max(−1 − O_{n+1}, 1 + O_{n+1})`.
-/

namespace Whist
namespace Interlaced

/-- A strictly increasing sequence of cards. -/
def Incr (g : Nat → Nat) : Prop := ∀ a b, a < b → g a < g b

theorem Incr.inj {g} (hg : Incr g) {a b} (e : g a = g b) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := hg _ _ h; omega
  · exact h
  · have := hg _ _ h; omega

/-- The cards in even positions (the follower's hand when the evens lead). -/
def lo (g : Nat → Nat) (n : Nat) : List Nat := (List.range n).map fun i => g (2 * i)

/-- The cards in odd positions. -/
def hi (g : Nat → Nat) (n : Nat) : List Nat := (List.range n).map fun i => g (2 * i + 1)

theorem mem_lo {g n x} : x ∈ lo g n ↔ ∃ i, i < n ∧ g (2 * i) = x := by simp [lo]

theorem mem_hi {g n x} : x ∈ hi g n ↔ ∃ i, i < n ∧ g (2 * i + 1) = x := by simp [hi]

theorem good {g} (hg : Incr g) (n : Nat) : Good n (hi g n) (lo g n) where
  lenL := by simp [hi]
  lenR := by simp [lo]
  nodupL := List.Pairwise.map _ (fun a b hab e => hab (by have := hg.inj e; omega)) List.nodup_range
  nodupR := List.Pairwise.map _ (fun a b hab e => hab (by have := hg.inj e; omega)) List.nodup_range
  disj := by
    intro a ha hb
    obtain ⟨i, _, rfl⟩ := mem_hi.1 ha
    obtain ⟨k, _, e⟩ := mem_lo.1 hb
    have := hg.inj e; omega

/-- The sequence `g` with positions `m` and `m + 1` deleted. -/
def del (g : Nat → Nat) (m : Nat) : Nat → Nat := fun k => if k < m then g k else g (k + 2)

theorem Incr.del {g} (hg : Incr g) (m : Nat) : Incr (del g m) := by
  intro a b hab
  simp only [Interlaced.del]
  split <;> split <;> first | omega | (apply hg; omega)

theorem Incr.succ {g} (hg : Incr g) : Incr (fun k => g (k + 1)) := fun _ _ h => hg _ _ (by omega)

/-- Erasing the `j`-th entry of `[h 0, …, h n]`. -/
theorem erase_map_range : ∀ (j : Nat) (h : Nat → Nat) (n : Nat), (∀ x y, h x = h y → x = y) →
    j ≤ n → ((List.range (n + 1)).map h).erase (h j) =
      (List.range n).map (fun i => if i < j then h i else h (i + 1))
  | 0, h, n, _, _ => by
    rw [List.range_succ_eq_map, List.map_cons, List.erase_cons_head, List.map_map]
    exact List.map_congr_left (fun i _ => by simp)
  | j + 1, h, 0, _, hj => absurd hj (by omega)
  | j + 1, h, n + 1, hinj, hj => by
    have ih := erase_map_range j (fun i => h (i + 1)) n
      (fun x y e => by have := hinj _ _ e; omega) (by omega)
    have hne : h 0 ≠ h (j + 1) := fun e => by have := hinj _ _ e; omega
    rw [List.range_succ_eq_map (n := n + 1), List.map_cons, List.map_map,
      List.erase_cons_tail (by simpa using hne),
      show h ∘ Nat.succ = fun i => h (i + 1) from rfl, ih,
      List.range_succ_eq_map (n := n), List.map_cons, List.map_map,
      ite_eq_left (Nat.zero_lt_succ j)]
    congr 1
    exact List.map_congr_left (fun i _ => by
      show _ = if i + 1 < j + 1 then _ else _
      by_cases h' : i < j
      · rw [ite_eq_left h', ite_eq_left (by omega)]
      · rw [ite_eq_right h', ite_eq_right (by omega)])

theorem hi_erase {g} (hg : Incr g) {n i m : Nat} (hin : i ≤ n) (hm : ∀ k, 2 * k + 1 < m ↔ k < i) :
    (hi g (n + 1)).erase (g (2 * i + 1)) = hi (del g m) n := by
  have e := erase_map_range i (fun k => g (2 * k + 1)) n
    (fun x y e => by have := hg.inj e; omega) hin
  unfold hi
  rw [e]
  exact List.map_congr_left fun k _ => by
    simp only [Interlaced.del]
    by_cases h : k < i
    · rw [ite_eq_left h, ite_eq_left ((hm k).2 h)]
    · rw [ite_eq_right h, ite_eq_right (mt (hm k).1 h), show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega]

theorem lo_erase {g} (hg : Incr g) {n i m : Nat} (hin : i ≤ n) (hm : ∀ k, 2 * k < m ↔ k < i) :
    (lo g (n + 1)).erase (g (2 * i)) = lo (del g m) n := by
  have e := erase_map_range i (fun k => g (2 * k)) n
    (fun x y e => by have := hg.inj e; omega) hin
  unfold lo
  rw [e]
  exact List.map_congr_left fun k _ => by
    simp only [Interlaced.del]
    by_cases h : k < i
    · rw [ite_eq_left h, ite_eq_left ((hm k).2 h)]
    · rw [ite_eq_right h, ite_eq_right (mt (hm k).1 h), show 2 * (k + 1) = 2 * k + 2 by omega]

/-- Deleting the top card from the odd positions and the bottom card from the even positions
swaps the roles. -/
theorem hi_erase_top {g} (hg : Incr g) (n : Nat) :
    (hi g (n + 1)).erase (g (2 * n + 1)) = lo (fun k => g (k + 1)) n := by
  have e := erase_map_range n (fun k => g (2 * k + 1)) n
    (fun x y e => by have := hg.inj e; omega) (Nat.le_refl n)
  unfold hi lo
  rw [e]
  exact List.map_congr_left fun k hk => by
    rw [ite_eq_left (List.mem_range.1 hk)]

theorem lo_erase_bot {g} (hg : Incr g) (n : Nat) :
    (lo g (n + 1)).erase (g 0) = hi (fun k => g (k + 1)) n := by
  have e := erase_map_range 0 (fun k => g (2 * k)) n
    (fun x y e => by have := hg.inj e; omega) (Nat.zero_le n)
  simp only [Nat.mul_zero] at e
  unfold lo hi
  rw [e]
  exact List.map_congr_left fun k _ => by
    rw [ite_eq_right (by omega), show 2 * (k + 1) = 2 * k + 1 + 1 by omega]

/-- When the follower wins a trick, winning with a lower card is at least as good. -/
theorem pay_win_mono {n L R a b b'} (h : Good (n + 1) L R) (ha : a ∈ L) (hb : b ∈ R)
    (hb' : b' ∈ R) (h1 : a < b') (h2 : b' < b) : pay n L R a b' ≤ pay n L R a b := by
  have hge := h.symm.erase hb ha
  have hb'R : b' ∈ R.erase b := (List.mem_erase_of_ne (by omega)).2 hb'
  obtain ⟨m1, _⟩ := mono hge hb'R h2 h.nodupR.not_mem_erase
    (fun h' => h.disj b (List.mem_of_mem_erase h') hb)
  have hp : (b :: (R.erase b).erase b').Perm (R.erase b') := by
    rw [List.erase_comm]
    exact (List.perm_cons_erase ((List.mem_erase_of_ne (by omega)).2 hb)).symm
  rw [V_perm hp (List.Perm.refl _)] at m1
  unfold pay
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

/-- **Odds on lead.** `O_{n+1} = −1 − E_n`. -/
theorem odds_step (n : Nat) (x : Int) (hE : ∀ g, Incr g → V n (hi g n) (lo g n) = x)
    (g : Nat → Nat) (hg : Incr g) : V (n + 1) (lo g (n + 1)) (hi g (n + 1)) = -1 - x := by
  have hG := (good hg (n + 1)).symm
  -- the lead `g (2i)` beaten by `g (2i+1)` leaves an interlaced position, the follower on lead
  have key : ∀ i, i ≤ n →
      pay n (lo g (n + 1)) (hi g (n + 1)) (g (2 * i)) (g (2 * i + 1)) = -1 - x := by
    intro i hin
    unfold pay
    rw [ite_eq_right (by have := hg (2 * i) (2 * i + 1) (by omega); omega),
      hi_erase hg hin (m := 2 * i) (by intro k; omega),
      lo_erase hg hin (m := 2 * i) (by intro k; omega), hE _ (hg.del _)]
  rw [V_succ]
  apply Int.le_antisymm
  · obtain ⟨a, ha, ea⟩ := maxOver_mem
      (f := fun a => minOver (fun b => pay n (lo g (n + 1)) (hi g (n + 1)) a b) (hi g (n + 1)))
      hG.ne_nil_left
    rw [ea]
    obtain ⟨i, hin, rfl⟩ := mem_lo.1 ha
    have hb : g (2 * i + 1) ∈ hi g (n + 1) := mem_hi.2 ⟨i, hin, rfl⟩
    have h1 := minOver_le (f := fun b => pay n (lo g (n + 1)) (hi g (n + 1)) (g (2 * i)) b) hb
    have h2 := key i (by omega)
    omega
  · have h0 : g 0 ∈ lo g (n + 1) := mem_lo.2 ⟨0, by omega, rfl⟩
    have h1 : g 1 ∈ hi g (n + 1) := mem_hi.2 ⟨0, by omega, rfl⟩
    refine Int.le_trans ?_ (le_maxOver h0)
    obtain ⟨b, hb, eb⟩ := minOver_mem
      (f := fun b => pay n (lo g (n + 1)) (hi g (n + 1)) (g 0) b) hG.ne_nil_right
    rw [eb]
    have k0 := key 0 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add] at k0
    obtain ⟨i, hin, rfl⟩ := mem_hi.1 hb
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp only [Nat.mul_zero, Nat.zero_add]; omega
    · have := pay_win_mono hG h0 hb h1 (hg 0 1 (by omega)) (hg 1 _ (by omega))
      omega

/-- **Evens on lead.** Bounds on `E_{n+2}` in terms of `E_{n+1}` and `O_{n+1}`. -/
theorem evens_step (n : Nat) (x1 y : Int)
    (hE1 : ∀ g, Incr g → V (n + 1) (hi g (n + 1)) (lo g (n + 1)) = x1)
    (hO : ∀ g, Incr g → V (n + 1) (lo g (n + 1)) (hi g (n + 1)) = y)
    (g : Nat → Nat) (hg : Incr g) :
    (1 + x1 ≤ V (n + 2) (hi g (n + 2)) (lo g (n + 2)) ∨
      -1 - y ≤ V (n + 2) (hi g (n + 2)) (lo g (n + 2))) ∧
    (V (n + 2) (hi g (n + 2)) (lo g (n + 2)) ≤ -1 - y ∨
      V (n + 2) (hi g (n + 2)) (lo g (n + 2)) ≤ 1 + y) := by
  have hG := good hg (n + 2)
  rw [V_succ]
  constructor
  · -- lead the lowest card `g 1`
    have h1 : g 1 ∈ hi g (n + 2) := mem_hi.2 ⟨0, by omega, rfl⟩
    have h2 : g 2 ∈ lo g (n + 2) := mem_lo.2 ⟨1, by omega, rfl⟩
    have hl := le_maxOver
      (f := fun a => minOver (fun b => pay (n + 1) (hi g (n + 2)) (lo g (n + 2)) a b)
        (lo g (n + 2))) h1
    obtain ⟨b, hb, eb⟩ := minOver_mem
      (f := fun b => pay (n + 1) (hi g (n + 2)) (lo g (n + 2)) (g 1) b) hG.ne_nil_right
    rw [eb] at hl
    obtain ⟨i, hin, rfl⟩ := mem_lo.1 hb
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · -- the follower ducks with `g 0`
      left
      have : pay (n + 1) (hi g (n + 2)) (lo g (n + 2)) (g 1) (g (2 * 0)) = 1 + x1 := by
        unfold pay
        rw [ite_eq_left (hg 0 1 (by omega)),
          show g 1 = g (2 * 0 + 1) from rfl,
          hi_erase hg (Nat.zero_le _) (m := 0) (by intro k; omega),
          lo_erase hg (Nat.zero_le _) (m := 0) (by intro k; omega), hE1 _ (hg.del _)]
      omega
    · -- the follower wins; winning with `g 2` is best
      right
      have hw : pay (n + 1) (hi g (n + 2)) (lo g (n + 2)) (g 1) (g 2) ≤
          pay (n + 1) (hi g (n + 2)) (lo g (n + 2)) (g 1) (g (2 * i)) := by
        rcases Nat.lt_or_ge i 2 with hi1 | hi2
        · rw [show 2 * i = 2 by omega]; exact Int.le_refl _
        · exact pay_win_mono hG h1 hb h2 (hg 1 2 (by omega)) (hg 2 _ (by omega))
      have : pay (n + 1) (hi g (n + 2)) (lo g (n + 2)) (g 1) (g 2) = -1 - y := by
        unfold pay
        rw [ite_eq_right (by have := hg 1 2 (by omega); omega),
          show g 2 = g (2 * 1) from rfl, show g 1 = g (2 * 0 + 1) from rfl,
          hi_erase hg (Nat.zero_le _) (m := 1) (by intro k; omega),
          lo_erase hg (by omega : 1 ≤ n + 1) (m := 1) (by intro k; omega), hO _ (hg.del _)]
      omega
  · obtain ⟨a, ha, ea⟩ := maxOver_mem
      (f := fun a => minOver (fun b => pay (n + 1) (hi g (n + 2)) (lo g (n + 2)) a b)
        (lo g (n + 2))) hG.ne_nil_left
    rw [ea]
    obtain ⟨i, hin, rfl⟩ := mem_hi.1 ha
    by_cases hin : i ≤ n
    · -- beaten by the card just above
      left
      have hb : g (2 * (i + 1)) ∈ lo g (n + 2) := mem_lo.2 ⟨i + 1, by omega, rfl⟩
      have hm := minOver_le
        (f := fun b => pay (n + 1) (hi g (n + 2)) (lo g (n + 2)) (g (2 * i + 1)) b) hb
      have : pay (n + 1) (hi g (n + 2)) (lo g (n + 2)) (g (2 * i + 1)) (g (2 * (i + 1))) =
          -1 - y := by
        unfold pay
        rw [ite_eq_right (by have := hg (2 * i + 1) (2 * (i + 1)) (by omega); omega),
          hi_erase hg (by omega : i ≤ n + 1) (m := 2 * i + 1) (by intro k; omega),
          lo_erase hg (by omega : i + 1 ≤ n + 1) (m := 2 * i + 1) (by intro k; omega),
          hO _ (hg.del _)]
      omega
    · -- the top card wins against `g 0`
      right
      have hi' : i = n + 1 := by omega
      subst hi'
      have hb : g 0 ∈ lo g (n + 2) := mem_lo.2 ⟨0, by omega, rfl⟩
      have hm := minOver_le
        (f := fun b => pay (n + 1) (hi g (n + 2)) (lo g (n + 2)) (g (2 * (n + 1) + 1)) b) hb
      have : pay (n + 1) (hi g (n + 2)) (lo g (n + 2)) (g (2 * (n + 1) + 1)) (g 0) = 1 + y := by
        unfold pay
        rw [ite_eq_left (hg 0 _ (by omega)), hi_erase_top hg, lo_erase_bot hg, hO _ hg.succ]
      omega

/-- `E_n = n mod 2` over any increasing sequence of cards. -/
theorem evens_val : ∀ (n : Nat) (g : Nat → Nat), Incr g → V n (hi g n) (lo g n) = (n % 2 : Nat)
  | 0, _, _ => rfl
  | 1, g, hg => by
    have : g 0 < g 1 := hg 0 1 (by omega)
    simp [V, hi, lo, maxOver, minOver, this]
  | n + 2, g, hg => by
    have hO := odds_step n _ (evens_val n)
    obtain ⟨h1, h2⟩ := evens_step n _ _ (evens_val (n + 1)) hO g hg
    omega

theorem odds_val (n : Nat) (g : Nat → Nat) (hg : Incr g) :
    V (n + 1) (lo g (n + 1)) (hi g (n + 1)) = -1 - (n % 2 : Nat) :=
  odds_step n _ (evens_val n) g hg

end Interlaced

/-- **Interlaced hands, evens on lead.** With cards `1..2n`, the evens leading against the
odds score `1` if `n` is odd and `0` if `n` is even. -/
theorem interlaced_evens (n : Nat) :
    V n ((List.range n).map fun i => 2 * i + 2) ((List.range n).map fun i => 2 * i + 1) =
      if n % 2 = 1 then 1 else 0 := by
  have := Interlaced.evens_val n (fun k => k + 1) (fun a b h => by show a + 1 < b + 1; omega)
  simp only [Interlaced.hi, Interlaced.lo] at this
  rw [this]
  split <;> omega

/-- **Interlaced hands, odds on lead.** The odds leading score two less than the evens. -/
theorem interlaced_odds (n : Nat) :
    V (n + 1) ((List.range (n + 1)).map fun i => 2 * i + 1)
        ((List.range (n + 1)).map fun i => 2 * i + 2) =
      V (n + 1) ((List.range (n + 1)).map fun i => 2 * i + 2)
        ((List.range (n + 1)).map fun i => 2 * i + 1) - 2 := by
  have h1 := Interlaced.odds_val n (fun k => k + 1) (fun a b h => by show a + 1 < b + 1; omega)
  have h2 := Interlaced.evens_val (n + 1) (fun k => k + 1) (fun a b h => by show a + 1 < b + 1; omega)
  simp only [Interlaced.hi, Interlaced.lo] at h1 h2
  rw [h1, h2]
  omega

end Whist
