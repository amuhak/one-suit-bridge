import Whist.Limit.Defs

/-!
# L3: rotations of a deal (`proof/limit.md` §4)

For a deal `d` and `r ≤ 2n`, let `c = X_r`. The rotated walk is `Y_t = X_{r+t} − c` (indices
mod `2n`), so every level-indexed quantity shifts by `c`: `D^Y_k = D_{k+c}`, `N^Y_k = N_{k+c}`,
`[m_Y, M_Y] = [m, M] − c`, `T^Y_k = T_{k+c} − c`, hence `𝐇(Y) = G(c) − c`. The last card of
`rot (r+1) d` is card `r + 1` of `d`, so `a(Y) = 1[ξ_{r+1} = −1]`.
-/

namespace Whist.Limit
open Whist

variable {n : Nat} {d : List Bool}

/-! ## Walk lemmas -/

theorem psum_cons (x : Bool) (xs : List Bool) : psum (x :: xs) = stepOf x + psum xs := by
  simp [psum]

theorem psum_append (xs ys : List Bool) : psum (xs ++ ys) = psum xs + psum ys := by
  simp [psum]

theorem psum_eq : ∀ xs : List Bool, psum xs = (xs.count false : Int) - xs.count true
  | [] => rfl
  | x :: xs => by
    rw [psum_cons, psum_eq xs]; cases x <;> simp [stepOf] <;> omega

theorem psum_deal (hd : d ∈ deals n) : psum d = 0 := by
  rw [psum_eq, count_false_of_mem_deals hd, (mem_deals.1 hd).2]; simp

theorem levelsFrom_shift (t : Int) : ∀ (xs : List Bool) (s : Int),
    levelsFrom (s + t) xs = (levelsFrom s xs).map (· + t)
  | [], s => by simp [levelsFrom]
  | x :: xs, s => by
    simp only [levelsFrom, List.map_cons]
    rw [show s + t + stepOf x = (s + stepOf x) + t by ring, levelsFrom_shift t xs]

theorem mem_levelsFrom_append : ∀ (ys zs : List Bool) (s x : Int),
    x ∈ levelsFrom s (ys ++ zs) ↔ x ∈ levelsFrom s ys ∨ x ∈ levelsFrom (s + psum ys) zs
  | [], zs, s, x => by
    simp only [List.nil_append, levelsFrom, List.mem_singleton]
    have : psum [] = 0 := rfl
    rw [this, add_zero]
    constructor
    · exact .inr
    · rintro (rfl | h)
      · exact self_mem_levelsFrom _ _
      · exact h
  | y :: ys, zs, s, x => by
    simp only [List.cons_append, levelsFrom, List.mem_cons]
    rw [mem_levelsFrom_append ys zs, psum_cons, ← add_assoc]
    tauto

theorem downFrom_shift (t : Int) : ∀ (xs : List Bool) (s : Int),
    downFrom (s + t) xs = (downFrom s xs).map (· + t)
  | [], s => by simp [downFrom]
  | true :: xs, s => by
    simp only [downFrom, List.map_cons]
    rw [show s + t - 1 = (s - 1) + t by ring, downFrom_shift t xs]
  | false :: xs, s => by
    simp only [downFrom]
    rw [show s + t + 1 = (s + 1) + t by ring, downFrom_shift t xs]

theorem downFrom_append : ∀ (ys zs : List Bool) (s : Int),
    downFrom s (ys ++ zs) = downFrom s ys ++ downFrom (s + psum ys) zs
  | [], zs, s => by
    have : psum [] = 0 := rfl
    simp [downFrom, this]
  | true :: ys, zs, s => by
    simp only [List.cons_append, downFrom, List.cons_append, psum_cons, stepOf, ite_true]
    rw [downFrom_append ys zs, show s + (-1 + psum ys) = s - 1 + psum ys by ring]
  | false :: ys, zs, s => by
    simp only [List.cons_append, downFrom, psum_cons, stepOf, Bool.false_eq_true, ite_false]
    rw [downFrom_append ys zs, show s + (1 + psum ys) = s + 1 + psum ys by ring]

theorem levelsFrom_getD : ∀ (xs : List Bool) (s : Int) (r : Nat), r ≤ xs.length →
    (levelsFrom s xs).getD r 0 = s + psum (xs.take r)
  | [], s, r, h => by
    have : r = 0 := by simpa using h
    subst this; simp [levelsFrom, psum]
  | x :: xs, s, 0, _ => by simp [levelsFrom, psum]
  | x :: xs, s, r + 1, h => by
    simp only [levelsFrom, List.getD_cons_succ, List.take_succ_cons, psum_cons]
    rw [levelsFrom_getD xs _ r (by simpa using h)]; ring

theorem lev_eq_psum (d : List Bool) {r : Nat} (hr : r ≤ d.length) :
    lev d r = psum (d.take r) := by
  unfold lev bridge; rw [levelsFrom_getD d 0 r hr, zero_add]

theorem lev_mem (d : List Bool) (r : Nat) : lev d r ∈ bridge d := by
  unfold lev
  by_cases h : r < (bridge d).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact zero_mem_bridge d

theorem pathMin_le_lev (d : List Bool) (r : Nat) : pathMin d ≤ lev d r := pathMin_le (lev_mem d r)
theorem lev_le_pathMax (d : List Bool) (r : Nat) : lev d r ≤ pathMax d := le_pathMax (lev_mem d r)

/-- For `r ≤ 2n`, with `a = take r d`, `b = drop r d`, `c = lev d r`. -/
theorem rot_split (hd : d ∈ deals n) {r : Nat} (hr : r ≤ 2 * n) :
    rot r d = d.drop r ++ d.take r ∧ d = d.take r ++ d.drop r ∧
      psum (d.drop r) = -lev d r := by
  have hl := (mem_deals.1 hd).1
  refine ⟨List.rotate_eq_drop_append_take (by omega), (List.take_append_drop r d).symm, ?_⟩
  have h0 : psum (d.take r ++ d.drop r) = 0 := by rw [List.take_append_drop]; exact psum_deal hd
  rw [psum_append, ← lev_eq_psum d (by omega)] at h0
  omega

theorem mem_levelsFrom_shift (t : Int) (xs : List Bool) (s x : Int) :
    x ∈ levelsFrom (s + t) xs ↔ x - t ∈ levelsFrom s xs := by
  rw [levelsFrom_shift]; simp only [List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨x - t, h, by ring⟩

theorem mem_bridge_swap (a b : List Bool) (h : psum a + psum b = 0) (x : Int) :
    x ∈ bridge (b ++ a) ↔ x + psum a ∈ bridge (a ++ b) := by
  have hb : psum b = -psum a := by omega
  unfold bridge
  rw [mem_levelsFrom_append, mem_levelsFrom_append, hb, mem_levelsFrom_shift, mem_levelsFrom_shift,
    show x - -psum a = x + psum a by ring, show x + psum a - psum a = x by ring]
  tauto

theorem mem_bridge_rot (hd : d ∈ deals n) {r : Nat} (hr : r ≤ 2 * n) (x : Int) :
    x ∈ bridge (rot r d) ↔ x + lev d r ∈ bridge d := by
  obtain ⟨h1, h2, h3⟩ := rot_split hd hr
  have hc : lev d r = psum (d.take r) := lev_eq_psum d (by have := (mem_deals.1 hd).1; omega)
  have := mem_bridge_swap (d.take r) (d.drop r) (by omega) x
  rw [List.take_append_drop] at this
  rw [h1, hc]; exact this

theorem rot_mem_deals (r : Nat) (hd : d ∈ deals n) : rot r d ∈ deals n := by
  obtain ⟨h1, h2⟩ := mem_deals.1 hd
  refine mem_deals.2 ⟨?_, ?_⟩
  · rw [rot, List.length_rotate, h1]
  · rw [rot, (List.rotate_perm d r).count_eq, h2]

/-- Rotation permutes the deals, so it preserves sums over deals. -/
theorem sum_rot {M : Type} [AddCommMonoid M] (n r : Nat) (f : List Bool → M) :
    ((deals n).map fun d => f (rot r d)).sum = ((deals n).map f).sum := by
  have hperm : ((deals n).map (rot r)).Perm (deals n) := by
    show ((deals n).map (fun l : List Bool => l.rotate r)).Perm (deals n)
    rw [List.perm_ext_iff_of_nodup ((nodup_deals n).map (List.rotate_injective r)) (nodup_deals n)]
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact rot_mem_deals r hy
    · intro hx
      refine List.mem_map.2 ⟨x.rotate (x.length * r - r), ?_, ?_⟩
      · exact rot_mem_deals _ hx
      · by_cases hl : x.length = 0
        · rw [List.length_eq_zero_iff] at hl; subst hl; simp
        · have : r ≤ x.length * r := Nat.le_mul_of_pos_left r (by omega)
          show (x.rotate (x.length * r - r)).rotate r = x
          rw [List.rotate_rotate, Nat.sub_add_cancel this, List.rotate_length_mul]
  have := (hperm.map f).sum_eq
  rw [List.map_map] at this
  exact this

theorem downLevels_rot_perm (hd : d ∈ deals n) {r : Nat} (hr : r ≤ 2 * n) :
    ((downLevels (rot r d)).map (· + lev d r)).Perm (downLevels d) := by
  obtain ⟨h1, h2, h3⟩ := rot_split hd hr
  have hc : lev d r = psum (d.take r) := lev_eq_psum d (by have := (mem_deals.1 hd).1; omega)
  have e1 := downFrom_shift (lev d r) (d.take r) (0 + -lev d r)
  rw [show (0 : Int) + -lev d r + lev d r = 0 by ring] at e1
  have e2 := downFrom_shift (lev d r) (d.drop r) 0
  unfold downLevels
  rw [h1, downFrom_append, List.map_append, h3, ← e1]
  conv_rhs => rw [h2]
  rw [downFrom_append, ← hc, e2]
  exact List.perm_append_comm

theorem D_rot (hd : d ∈ deals n) {r : Nat} (hr : r ≤ 2 * n) (k : Int) :
    D (rot r d) k = D d (k + lev d r) := by
  unfold D
  rw [← (downLevels_rot_perm hd hr).count_eq]
  exact (List.count_map_of_injective (downLevels (rot r d)) (· + lev d r)
    (add_left_injective _) k).symm

theorem N_rot (hd : d ∈ deals n) {r : Nat} (hr : r ≤ 2 * n) (k : Int) :
    N (rot r d) k = N d (k + lev d r) := by
  unfold N
  rw [← (downLevels_rot_perm hd hr).countP_eq, List.countP_map]
  apply List.countP_congr
  intro x _
  simp

theorem pathMin_rot (hd : d ∈ deals n) {r : Nat} (hr : r ≤ 2 * n) :
    pathMin (rot r d) = pathMin d - lev d r := by
  apply le_antisymm
  · exact pathMin_le ((mem_bridge_rot hd hr _).2 (by simpa using pathMin_mem d))
  · have := pathMin_le ((mem_bridge_rot hd hr _).1 (pathMin_mem (rot r d)))
    omega

theorem pathMax_rot (hd : d ∈ deals n) {r : Nat} (hr : r ≤ 2 * n) :
    pathMax (rot r d) = pathMax d - lev d r := by
  apply le_antisymm
  · have := le_pathMax ((mem_bridge_rot hd hr _).1 (pathMax_mem (rot r d)))
    omega
  · exact le_pathMax ((mem_bridge_rot hd hr _).2 (by simpa using pathMax_mem d))

theorem Tp_rot (hd : d ∈ deals n) {r : Nat} (hr : r ≤ 2 * n) (k : Int) :
    Tp n (rot r d) k = Tp n d (k + lev d r) - lev d r := by
  unfold Tp; rw [N_rot hd hr]; ring

theorem Tp_le_of_ge_min (hd : d ∈ deals n) (t : Nat) (ht : (t : Int) ≤ pathMax d - pathMin d) :
    Tp n d (pathMin d + t) ≤ n + pathMin d - t := by
  induction t with
  | zero => rw [Nat.cast_zero, add_zero, Tp_of_le_min hd le_rfl]; omega
  | succ t ih =>
    have h1 := ih (by push_cast at ht; omega)
    have h2 := D_pos hd (k := pathMin d + t) (by omega) (by push_cast at ht; omega)
    have h3 := Tp_succ n d (pathMin d + t)
    push_cast
    rw [← add_assoc]; omega

theorem pathMax_le_min_add (hd : d ∈ deals n) : pathMax d ≤ pathMin d + n := by
  have hmM : pathMin d ≤ pathMax d := le_trans (pathMin_nonpos d) (pathMax_nonneg d)
  have h := Tp_le_of_ge_min hd (pathMax d - pathMin d).toNat (by omega)
  rw [show pathMin d + ((pathMax d - pathMin d).toNat : Int) = pathMax d by omega,
    Tp_of_max_le le_rfl] at h
  omega

/-- `G(c)` is the largest `j ∈ [m, M]` with `T_j ≥ c`, for `c ∈ [m, M]`. -/
theorem G_spec (hd : d ∈ deals n) {c : Int} (_h1 : pathMin d ≤ c) (h2 : c ≤ pathMax d) :
    pathMin d ≤ G n d c ∧ G n d c ≤ pathMax d ∧ c ≤ Tp n d (G n d c) ∧
      ∀ j, G n d c < j → j ≤ pathMax d → Tp n d j < c := by
  have hmM : pathMin d ≤ pathMax d := le_trans (pathMin_nonpos d) (pathMax_nonneg d)
  have hmem : ∀ k, k ∈ (intRange (pathMin d) (pathMax d)).filter
      (fun k => decide (c ≤ Tp n d k)) ↔ (pathMin d ≤ k ∧ k ≤ pathMax d) ∧ c ≤ Tp n d k := by
    intro k; simp [mem_intRange]
  have hm : pathMin d ∈ (intRange (pathMin d) (pathMax d)).filter
      (fun k => decide (c ≤ Tp n d k)) := by
    refine (hmem _).2 ⟨⟨le_rfl, hmM⟩, ?_⟩
    rw [Tp_of_le_min hd le_rfl]; have := pathMax_le_min_add hd; omega
  have hin : G n d c ∈ (intRange (pathMin d) (pathMax d)).filter
      (fun k => decide (c ≤ Tp n d k)) := by
    rcases foldr_max_mem (pathMin d) ((intRange (pathMin d) (pathMax d)).filter
      (fun k => decide (c ≤ Tp n d k))) with h | h
    · unfold G; rw [h]; exact hm
    · exact h
  obtain ⟨⟨h3, h4⟩, h5⟩ := (hmem _).1 hin
  refine ⟨h3, h4, h5, fun k hk hkM => ?_⟩
  by_contra hneg
  have : k ≤ G n d c := foldr_max_ge ((hmem k).2 ⟨⟨by omega, hkM⟩, by omega⟩)
  omega

/-- `𝐇(ρ_r ξ) = G(X_r) − X_r`. -/
theorem median_rot (hd : d ∈ deals n) {r : Nat} (hr : r ≤ 2 * n) :
    median n (rot r d) = G n d (lev d r) - lev d r := by
  have hs := G_spec hd (pathMin_le_lev d r) (lev_le_pathMax d r)
  obtain ⟨s1, s2, s3, s4⟩ := hs
  refine median_eq_of (rot_mem_deals r hd) ?_ ?_ ?_ ?_
  · rw [pathMin_rot hd hr]; omega
  · rw [pathMax_rot hd hr]; omega
  · rw [Tp_rot hd hr, sub_add_cancel]; omega
  · rw [pathMax_rot hd hr]
    by_cases h : G n d (lev d r) = pathMax d
    · left; omega
    · right
      have := s4 (G n d (lev d r) + 1) (by omega) (by omega)
      rw [Tp_rot hd hr, show G n d (lev d r) - lev d r + 1 + lev d r = G n d (lev d r) + 1 by ring]
      omega

/-- `D^Y_{𝐇(Y)} = D_{G(X_r)}`. -/
theorem Dmed_rot (hd : d ∈ deals n) {r : Nat} (hr : r ≤ 2 * n) :
    D (rot r d) (median n (rot r d)) = D d (G n d (lev d r)) := by
  rw [D_rot hd hr, median_rot hd hr, sub_add_cancel]

theorem eastAce_iff_last (hd : d ∈ deals n) (hn : 1 ≤ n) :
    eastAce n d = true ↔ d.getD (2 * n - 1) false = false := by
  have hl := (mem_deals.1 hd).1
  have hne := wCard_ne_eCard hd (i := n) (j := n) (by omega) le_rfl (by omega) le_rfl
  have hw := wCard_mem hd (i := n) (by omega) le_rfl
  have he := eCard_mem hd (i := n) (by omega) le_rfl
  have hw' := (mem_cardsOf.1 (show wCard d n ∈ cardsOf true 1 d from hw)).2.1
  have he' := (mem_cardsOf.1 (show eCard d n ∈ cardsOf false 1 d from he)).2.1
  have hget : d[2 * n - 1]? = some (d.getD (2 * n - 1) false) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  unfold eastAce
  simp only [decide_eq_true_eq]
  cases hb : d.getD (2 * n - 1) false
  · have h2n : 2 * n ∈ followerHand d := by
      rw [followerHand, mem_cardsOf]; refine ⟨by omega, by omega, ?_⟩
      rw [show 2 * n - 1 = 2 * n - 1 from rfl, hget, hb]
    have := (eCard_bounds hd h2n).2
    simp only [iff_true]; omega
  · have h2n : 2 * n ∈ leaderHand d := by
      rw [leaderHand, mem_cardsOf]; refine ⟨by omega, by omega, ?_⟩
      rw [hget, hb]
    have := (wCard_bounds hd h2n).2
    simp only [Bool.true_eq_false, iff_false]; omega

/-- The ace of `ρ_{r+1} ξ` is card `r + 1` of `ξ`. -/
theorem aceW_rot (hd : d ∈ deals n) {r : Nat} (hr : r < 2 * n) :
    aceW n (rot (r + 1) d) = if d.getD r false then 1 else 0 := by
  have hd' := rot_mem_deals (r + 1) hd
  have hl := (mem_deals.1 hd).1
  have hlast : (rot (r + 1) d).getD (2 * n - 1) false = d.getD r false := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, rot,
      List.getElem?_eq_getElem (by rw [List.length_rotate]; omega), List.getElem?_eq_getElem (by omega),
      List.getElem_rotate]
    simp only [Option.getD_some]
    have hmod : (2 * n - 1 + (r + 1)) % (2 * n) = r := by
      rw [show 2 * n - 1 + (r + 1) = r + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    simp only [hl, hmod]
  unfold aceW
  rw [← hlast]
  cases hb : (rot (r + 1) d).getD (2 * n - 1) false
  · have := (eastAce_iff_last hd' (by omega)).2 hb
    simp [this]
  · have : eastAce n (rot (r + 1) d) ≠ true := fun h => by
      have := (eastAce_iff_last hd' (by omega)).1 h; rw [hb] at this; simp at this
    simp at this; simp [this]

/-- `ρ_r ξ ∈ NZ` iff some `T_j`, `j ∈ [m, M]`, is within `2` of `X_r`. -/
theorem nearZero_rot (hd : d ∈ deals n) {r : Nat} (hr : r ≤ 2 * n) :
    nearZero n (rot r d) = true ↔
      ∃ j, pathMin d ≤ j ∧ j ≤ pathMax d ∧ |Tp n d j - lev d r| ≤ 2 := by
  unfold nearZero
  rw [List.any_eq_true]
  simp only [mem_intRange, decide_eq_true_eq, pathMin_rot hd hr, pathMax_rot hd hr, abs_le]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, h3, h4⟩
    rw [Tp_rot hd hr] at h3 h4
    exact ⟨k + lev d r, by omega, by omega, by omega, by omega⟩
  · rintro ⟨j, h1, h2, h3, h4⟩
    refine ⟨j - lev d r, ⟨by omega, by omega⟩, ?_⟩
    rw [Tp_rot hd hr, sub_add_cancel]
    omega

end Whist.Limit
