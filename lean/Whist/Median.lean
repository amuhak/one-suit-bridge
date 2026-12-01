import Whist.Bridge

/-!
# `𝐇 = H̲` (`proof/L6.md` §6), and the shape of `(H̲, H̄)`

`Hbars_cases`: on every deal, either
* (**Z**) some `T_k` with `k ∈ [m, M]` vanishes, and `H̲ = H̄ = 𝐇` with `T_𝐇 = 0`; or
* (not **Z**) `H̲ = 𝐇`, `H̄ = 𝐇 + 1`, `−n < m`, `M < n`, `T_𝐇 > 0 > T_{𝐇+1}`.

In particular `Hlo_eq_median : H̲ = 𝐇` on every deal.
-/

namespace Whist

/-! ## Hands are sorted -/

theorem cardsOf_pairwise (p : Bool) : ∀ (s : Nat) (xs : List Bool),
    (cardsOf p s xs).Pairwise (· < ·)
  | _, [] => List.Pairwise.nil
  | s, x :: xs => by
    by_cases h : x = p
    · simp only [cardsOf, h, ite_true]
      refine List.pairwise_cons.2 ⟨fun c hc => ?_, cardsOf_pairwise p (s + 1) xs⟩
      have := mem_cardsOf_ge hc; omega
    · simp only [cardsOf, h, ite_false]; exact cardsOf_pairwise p (s + 1) xs

theorem getD_le_getD {l : List Nat} (hl : l.Pairwise (· < ·)) {i j : Nat} (hij : i ≤ j)
    (hj : j < l.length) : l.getD i 0 ≤ l.getD j 0 := by
  rw [← List.getElem_eq_getD (h := by omega), ← List.getElem_eq_getD (h := hj)]
  rcases Nat.lt_or_eq_of_le hij with h | rfl
  · exact Nat.le_of_lt (List.pairwise_iff_getElem.1 hl i j (by omega) hj h)
  · exact Nat.le_refl _

theorem exists_getD_of_mem {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i, i < l.length ∧ l.getD i 0 = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨i, hi, (List.getElem_eq_getD _).symm⟩

section Deal

variable {n : Nat} {d : List Bool}

theorem length_leaderHand (hd : d ∈ deals n) : (leaderHand d).length = n :=
  (good_of_mem_deals hd).1.lenL

theorem length_followerHand (hd : d ∈ deals n) : (followerHand d).length = n :=
  (good_of_mem_deals hd).1.lenR

theorem wCard_le (hd : d ∈ deals n) {i j : Int} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    wCard d i ≤ wCard d j := by
  have hl := length_leaderHand hd
  unfold leaderHand at hl
  exact getD_le_getD (cardsOf_pairwise true 1 d) (by omega) (by omega)

theorem eCard_le (hd : d ∈ deals n) {i j : Int} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    eCard d i ≤ eCard d j := by
  have hl := length_followerHand hd
  unfold followerHand at hl
  exact getD_le_getD (cardsOf_pairwise false 1 d) (by omega) (by omega)

theorem wCard_mem (hd : d ∈ deals n) {i : Int} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    wCard d i ∈ leaderHand d :=
  getD_mem (by rw [length_leaderHand hd]; omega)

theorem eCard_mem (hd : d ∈ deals n) {i : Int} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    eCard d i ∈ followerHand d :=
  getD_mem (by rw [length_followerHand hd]; omega)

/-- Every West card is at least `W_1` and at most `W_n`. -/
theorem wCard_bounds (hd : d ∈ deals n) {w : Nat} (hw : w ∈ leaderHand d) :
    wCard d 1 ≤ w ∧ w ≤ wCard d n := by
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem hw
  rw [length_leaderHand hd] at hi
  exact ⟨wCard_le hd (i := 1) (j := i + 1) le_rfl (by omega) (by omega) |>.trans_eq
      (by simp [wCard]),
    (show (leaderHand d).getD i 0 = wCard d (i + 1) by simp [wCard]) ▸
      wCard_le hd (by omega) (by omega) le_rfl⟩

theorem eCard_bounds (hd : d ∈ deals n) {e : Nat} (he : e ∈ followerHand d) :
    eCard d 1 ≤ e ∧ e ≤ eCard d n := by
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem he
  rw [length_followerHand hd] at hi
  exact ⟨eCard_le hd (i := 1) (j := i + 1) le_rfl (by omega) (by omega) |>.trans_eq
      (by simp [eCard]),
    (show (followerHand d).getD i 0 = eCard d (i + 1) by simp [eCard]) ▸
      eCard_le hd (by omega) (by omega) le_rfl⟩

theorem wCard_ne_eCard (hd : d ∈ deals n) {i j : Int} (hi1 : 1 ≤ i) (hi2 : i ≤ n)
    (hj1 : 1 ≤ j) (hj2 : j ≤ n) : wCard d i ≠ eCard d j := fun h =>
  (good_of_mem_deals hd).1.disj _ (wCard_mem hd hi1 hi2) (h ▸ eCard_mem hd hj1 hj2)

/-! ## Entries of `A` and the corner diagonals -/

theorem A_bounds (n : Nat) (d : List Bool) (i j : Int) : -1 ≤ A n d i j ∧ A n d i j ≤ 1 := by
  unfold A; split_ifs <;> omega

theorem A_eq_one {i j : Int} (h1 : 1 ≤ i) (h2 : i ≤ n) (h3 : 1 ≤ j) (h4 : j ≤ n)
    (h : eCard d j < wCard d i) : A n d i j = 1 := by
  unfold A; rw [ite_eq_left ⟨h1, h2, h3, h4⟩, ite_eq_left h]

theorem A_eq_neg_one {i j : Int} (h1 : 1 ≤ i) (h2 : i ≤ n) (h3 : 1 ≤ j) (h4 : j ≤ n)
    (h : wCard d i < eCard d j) : A n d i j = -1 := by
  unfold A; rw [ite_eq_left ⟨h1, h2, h3, h4⟩, ite_eq_right (by omega)]

theorem sumFrom_eq_zero {f : Int → Int} : ∀ {lo : Int} {c : Nat},
    (∀ i, lo ≤ i → i < lo + c → f i = 0) → sumFrom f lo c = 0
  | _, 0, _ => rfl
  | lo, c + 1, h => by
    simp only [sumFrom]
    rw [h lo le_rfl (by omega), sumFrom_eq_zero (fun i h1 h2 => h i (by omega) (by omega))]
    rfl

theorem sumFrom_add (f : Int → Int) : ∀ (lo : Int) (a b : Nat),
    sumFrom f lo (a + b) = sumFrom f lo a + sumFrom f (lo + a) b
  | lo, 0, b => by simp [sumFrom]
  | lo, a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [sumFrom]
    rw [sumFrom_add f (lo + 1) a b]
    push_cast; rw [show lo + 1 + (a : Int) = lo + (a + 1) by ring]; ring

theorem sumFrom_shift (f : Int → Int) (s : Int) : ∀ (lo : Int) (c : Nat),
    sumFrom f (lo + s) c = sumFrom (fun j => f (j + s)) lo c
  | _, 0 => rfl
  | lo, c + 1 => by
    simp only [sumFrom]
    rw [show lo + s + 1 = (lo + 1) + s by ring, sumFrom_shift f s (lo + 1) c]

theorem sumFrom_one (f : Int → Int) (lo : Int) : sumFrom f lo 1 = f lo := by
  simp [sumFrom]

/-- `T_{n−1} = A_{1,n}`. -/
theorem T_top (hn : 1 ≤ n) : T n d (n - 1) = A n d 1 n := by
  unfold T isum
  rw [show ((n : Int) + 1 - 1).toNat = 1 + (n - 1) by omega, sumFrom_add, sumFrom_one,
    sumFrom_eq_zero, add_zero, show (1 : Int) + (n - 1) = n by ring]
  intro i h1 _
  unfold A; rw [ite_eq_right (by omega)]

/-- `T_{1−n} = A_{n,1}`. -/
theorem T_bot (hn : 1 ≤ n) : T n d (1 - n) = A n d n 1 := by
  unfold T isum
  rw [show ((n : Int) + 1 - 1).toNat = (n - 1) + 1 by omega, sumFrom_add, sumFrom_one,
    sumFrom_eq_zero, zero_add]
  · congr 1 <;> push_cast [Nat.cast_sub hn] <;> ring
  · intro i _ h2
    unfold A; rw [ite_eq_right (by push_cast [Nat.cast_sub hn] at h2; omega)]

theorem A_top_of_allWestHigh (hd : d ∈ deals n) (hn : 1 ≤ n) (h : allWestHigh d = true) :
    A n d 1 n = 1 := by
  simp only [allWestHigh, List.all_eq_true, decide_eq_true_eq] at h
  exact A_eq_one le_rfl (by omega) (by omega) le_rfl
    (h _ (wCard_mem hd le_rfl (by omega)) _ (eCard_mem hd (by omega) le_rfl))

theorem A_top_of_not_allWestHigh (hd : d ∈ deals n) (hn : 1 ≤ n) (h : allWestHigh d = false) :
    A n d 1 n = -1 := by
  have h' : ¬ allWestHigh d = true := by simp [h]
  simp only [allWestHigh, List.all_eq_true, decide_eq_true_eq, not_forall, not_lt] at h'
  obtain ⟨w, hw, e, he, hwe⟩ := h'
  have hne : w ≠ e := fun h => (good_of_mem_deals hd).1.disj w hw (h ▸ he)
  have := (wCard_bounds hd hw).1
  have := (eCard_bounds hd he).2
  exact A_eq_neg_one le_rfl (by omega) (by omega) le_rfl (by omega)

theorem A_bot_of_allEastHigh (hd : d ∈ deals n) (hn : 1 ≤ n) (h : allEastHigh d = true) :
    A n d n 1 = -1 := by
  simp only [allEastHigh, List.all_eq_true, decide_eq_true_eq] at h
  exact A_eq_neg_one (by omega) le_rfl le_rfl (by omega)
    (h _ (eCard_mem hd le_rfl (by omega)) _ (wCard_mem hd (by omega) le_rfl))

theorem A_bot_of_not_allEastHigh (hd : d ∈ deals n) (hn : 1 ≤ n) (h : allEastHigh d = false) :
    A n d n 1 = 1 := by
  have h' : ¬ allEastHigh d = true := by simp [h]
  simp only [allEastHigh, List.all_eq_true, decide_eq_true_eq, not_forall, not_lt] at h'
  obtain ⟨e, he, w, hw, hew⟩ := h'
  have hne : w ≠ e := fun h => (good_of_mem_deals hd).1.disj w hw (h ▸ he)
  have := (wCard_bounds hd hw).2
  have := (eCard_bounds hd he).1
  exact A_eq_one (by omega) le_rfl le_rfl (by omega) (by omega)

/-! ## The zero case `Z` -/

/-- `Z`: `T_k = 0` for some `k ∈ [m, M]`. -/
def zeroCase (n : Nat) (d : List Bool) : Bool :=
  (intRange (pathMin d) (pathMax d)).any fun k => Tp n d k == 0

theorem zeroCase_iff : zeroCase n d = true ↔
    ∃ k, pathMin d ≤ k ∧ k ≤ pathMax d ∧ Tp n d k = 0 := by
  simp [zeroCase, mem_intRange, and_assoc]

theorem median_cases (hd : d ∈ deals n) :
    (zeroCase n d = true ∧ Tp n d (median n d) = 0) ∨
    (zeroCase n d = false ∧ median n d < pathMax d ∧ 0 < Tp n d (median n d) ∧
      Tp n d (median n d + 1) < 0) := by
  obtain ⟨s1, s2, s3, s4⟩ := median_spec (n := n) hd
  cases hz : zeroCase n d
  · right
    have hne : Tp n d (median n d) ≠ 0 := fun h0 => by
      have := zeroCase_iff.2 ⟨_, s1, s2, h0⟩; rw [hz] at this; exact Bool.false_ne_true this
    have hlt : median n d < pathMax d := by
      by_contra hge
      have := Tp_of_max_le (n := n) (d := d) (k := median n d) (by omega)
      have := pathMax_le hd
      omega
    exact ⟨rfl, hlt, by omega, s4 _ (by omega) (by omega)⟩
  · left
    obtain ⟨k, h1, h2, h3⟩ := zeroCase_iff.1 hz
    rw [median_eq_of_zero hd h1 h2 h3]
    exact ⟨rfl, h3⟩

/-! ## `(H̲, H̄)` -/

theorem Hbars_cases (hd : d ∈ deals n) :
    (zeroCase n d = true ∧ Hbars n d = (median n d, median n d) ∧ Tp n d (median n d) = 0) ∨
    (zeroCase n d = false ∧ Hbars n d = (median n d, median n d + 1) ∧
      -(n : Int) < pathMin d ∧ pathMax d < n ∧ median n d < pathMax d ∧
      0 < Tp n d (median n d) ∧ Tp n d (median n d + 1) < 0) := by
  -- `n = 0`: the empty deal.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : d = [] := List.eq_nil_of_length_eq_zero (by simpa using (mem_deals.1 hd).1)
    subst this
    left; decide
  have hm := pathMin_ge hd
  have hM := pathMax_le hd
  have hm0 := pathMin_nonpos d
  have hM0 := pathMax_nonneg d
  -- the corner values of `T`, through the path
  have htop : Tp n d (n - 1) = A n d 1 n := by
    rw [← T_eq_Tp hd (by omega) (by omega), T_top hn]
  have hbot : Tp n d (1 - n) = A n d n 1 := by
    rw [← T_eq_Tp hd (by omega) (by omega), T_bot hn]
  -- a zero of `T` in `[m, M]` determines everything
  have zero_case : ∀ k, pathMin d ≤ k → k ≤ pathMax d → Tp n d k = 0 →
      zeroCase n d = true ∧ median n d = k :=
    fun k h1 h2 h3 => ⟨zeroCase_iff.2 ⟨k, h1, h2, h3⟩, median_eq_of_zero hd h1 h2 h3⟩
  unfold Hbars
  cases hW : allWestHigh d
  · cases hE : allEastHigh d
    · -- Neither hand holds all the high cards: `−n < m` and `M < n`.
      simp only [Bool.false_eq_true, ite_false]
      have hm' : 1 - (n : Int) ≤ pathMin d := by
        by_contra hlt
        have := Tp_strictAnti (n := n) hd (a := pathMin d) (b := 1 - n) le_rfl (by omega)
          (by omega)
        rw [hbot, A_bot_of_not_allEastHigh hd hn hE, Tp_of_le_min hd le_rfl] at this
        omega
      have hM' : pathMax d ≤ n - 1 := by
        by_contra hlt
        have := Tp_strictAnti (n := n) hd (a := n - 1) (b := pathMax d) (by omega) (by omega)
          le_rfl
        rw [htop, A_top_of_not_allWestHigh hd hn hW, Tp_of_max_le le_rfl] at this
        omega
      -- `T` agrees with `Tp` on the searched range
      have hTT : ∀ k, 1 - (n : Int) ≤ k → k ≤ n - 1 → T n d k = Tp n d k :=
        fun k h1 h2 => T_eq_Tp hd (by omega) (by omega)
      -- outside `[m, M]`, `Tp` has a strict sign
      have hlow : ∀ k, 1 - (n : Int) ≤ k → k < pathMin d → 0 < Tp n d k := fun k h1 h2 => by
        rw [Tp_of_le_min hd (by omega)]; omega
      have hhigh : ∀ k : Int, k ≤ (n : Int) - 1 → pathMax d < k → Tp n d k < 0 := fun k h1 h2 => by
        rw [Tp_of_max_le (by omega)]; omega
      split
      · -- a zero `T_k = 0` was found
        next k hk =>
        have hk1 := List.find?_some hk
        have hk2 := mem_intRange.1 (List.mem_of_find?_eq_some hk)
        simp only [beq_iff_eq] at hk1
        rw [hTT k (by omega) (by omega)] at hk1
        have h1 : pathMin d ≤ k := by
          by_contra h; have := hlow k (by omega) (by omega); omega
        have h2 : k ≤ pathMax d := by
          by_contra h; have := hhigh k (by omega) (by omega); omega
        obtain ⟨hz, hmed⟩ := zero_case k h1 h2 hk1
        left; exact ⟨hz, by rw [hmed], by rw [hmed]; exact hk1⟩
      · next hnone =>
        have hz : zeroCase n d = false := by
          cases hzz : zeroCase n d
          · rfl
          · obtain ⟨k, h1, h2, h3⟩ := zeroCase_iff.1 hzz
            have := List.find?_eq_none.1 hnone k (mem_intRange.2 ⟨by omega, by omega⟩)
            simp only [beq_iff_eq] at this
            exact absurd (by rw [hTT k (by omega) (by omega)]; exact h3) this
        rcases median_cases (n := n) hd with ⟨hz', _⟩ | ⟨_, hlt, hpos, hneg⟩
        · rw [hz] at hz'; exact absurd hz' Bool.false_ne_true
        obtain ⟨s1, s2, -, -⟩ := median_spec (n := n) hd
        split
        · next k hk =>
          have hk1 := List.find?_some hk
          have hk2 := mem_intRange.1 (List.mem_of_find?_eq_some hk)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hk1
          rw [hTT k (by omega) (by omega), hTT (k + 1) (by omega) (by omega)] at hk1
          have h1 : pathMin d ≤ k := by
            by_contra h
            have := Tp_of_le_min (n := n) hd (k := k + 1) (by omega); omega
          have h2 : k < pathMax d := by
            by_contra h
            have := Tp_of_max_le (n := n) (d := d) (k := k) (by omega); omega
          have hmed := median_eq_of hd h1 h2.le (by omega) (.inr hk1.2)
          right
          exact ⟨hz, by rw [hmed], by omega, by omega, hlt, hpos, hneg⟩
        · next hnone2 =>
          exfalso
          have := List.find?_eq_none.1 hnone2 (median n d)
            (mem_intRange.2 ⟨by omega, by omega⟩)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at this
          rw [hTT _ (by omega) (by omega), hTT _ (by omega) (by omega)] at this
          exact this ⟨hpos, hneg⟩
    · -- All of East's cards are high: `m = −n`.
      simp only [Bool.false_eq_true, ite_false, ite_true]
      have hmn : pathMin d = -n := by
        by_contra hne
        have := Tp_of_le_min (n := n) hd (k := 1 - n) (by omega)
        rw [hbot, A_bot_of_allEastHigh hd hn hE] at this
        omega
      obtain ⟨hz, hmed⟩ := zero_case (pathMin d) le_rfl (by omega)
        (by rw [Tp_of_le_min hd le_rfl]; omega)
      left
      exact ⟨hz, by rw [hmed, hmn], by rw [hmed, Tp_of_le_min hd le_rfl]; omega⟩
  · -- All of West's cards are high: `M = n`.
    simp only [ite_true]
    have hMn : pathMax d = n := by
      by_contra hne
      have := Tp_of_max_le (n := n) (d := d) (k := n - 1) (by omega)
      rw [htop, A_top_of_allWestHigh hd hn hW] at this
      omega
    obtain ⟨hz, hmed⟩ := zero_case (pathMax d) (by omega) le_rfl
      (by rw [Tp_of_max_le le_rfl]; omega)
    left
    exact ⟨hz, by rw [hmed, hMn], by rw [hmed, Tp_of_max_le le_rfl]; omega⟩

/-- **`𝐇 = H̲`** (`proof/L6.md` §6): on every deal, Wästlund's `H̲` is the median level. -/
theorem Hlo_eq_median (hd : d ∈ deals n) : Hlo n d = median n d := by
  rcases Hbars_cases hd with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp [Hlo, h]

end Deal

/-! ## Condition 3 of Theorem 9.1 is the paper's `∃ k` -/

theorem isum_of_lt {lo hi : Int} (h : hi < lo) (f : Int → Int) : isum lo hi f = 0 := by
  unfold isum; rw [show (hi + 1 - lo).toNat = 0 by omega]; rfl

/-- Given condition E1, the bounded search in `condE3` is "there is an integer `k`". -/
theorem condE3_iff {n : Nat} {d : List Bool} (h1 : condE1 n d = true) :
    condE3 n d = true ↔ ∃ k : Int,
      0 < (isum 2 (2 * k) fun i => A n d i (i + Hlo n d)) ∧
      0 < (isum (2 * k + 1) (n - Hhi n d - 1) fun i => A n d i (i + Hhi n d)) := by
  simp only [condE1, decide_eq_true_eq] at h1
  simp only [condE3, List.any_eq_true, mem_intRange, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, -, hk⟩; exact ⟨k, hk⟩
  · rintro ⟨k, hk1, hk2⟩
    refine ⟨k, ⟨?_, ?_⟩, hk1, hk2⟩
    · by_contra h; rw [isum_of_lt (by omega)] at hk1; omega
    · by_contra h; rw [isum_of_lt (by omega)] at hk2; omega

/-- Given condition W1, the bounded search in `condW3` is "there is an integer `k`". -/
theorem condW3_iff {n : Nat} {d : List Bool} (h1 : condW1 n d = true) :
    condW3 n d = true ↔ ∃ k : Int,
      (isum 2 (2 * k) fun i => A n d (i - Hhi n d) i) < 0 ∧
      (isum (2 * k + 1) (n + Hlo n d - 1) fun i => A n d (i - Hlo n d) i) < 0 := by
  simp only [condW1, decide_eq_true_eq] at h1
  simp only [condW3, List.any_eq_true, mem_intRange, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, -, hk⟩; exact ⟨k, hk⟩
  · rintro ⟨k, hk1, hk2⟩
    refine ⟨k, ⟨?_, ?_⟩, hk1, hk2⟩
    · by_contra h; rw [isum_of_lt (by omega)] at hk1; omega
    · by_contra h; rw [isum_of_lt (by omega)] at hk2; omega

end Whist
