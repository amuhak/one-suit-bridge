import Whist.Wastlund
import Whist.Fast
import Whist.MathlibDeps

/-!
# L1: the bridge encoding of a deal (`proof/limit.md` §0, §2)

Read the cards upward; card `r` gives the step `ξ_r = −1` if West (the leader) holds it and
`+1` if East does. The walk `X_0 = 0, X_r = ξ_1 + ⋯ + ξ_r` returns to `0` at `r = 2n`.

* `bridge d = [X_0, …, X_{2n}]`; `pathMin d = m = min X`, `pathMax d = M = max X`.
* `downLevels d = [d_1, …, d_n]`, the level after the `i`-th down-step (West's `i`-th card).
* `D d c = #{i : d_i = c}`, `N d k = #{i : d_i ≥ k}` (`= Σ_{c ≥ k} D_c`, see `N_eq_D_add_N`).
* `Tp n d k = 2 N_k − n + k`, the diagonal sum expressed through the path.
* `median n d = 𝐇 = max {k ∈ [m, M] : Tp k ≥ 0}`.

Main results, for every deal `d ∈ deals n`:
* `T_eq_Tp` (Lemma 1): Wästlund's diagonal sum `T_k = 2N_k − n + k` for `|k| ≤ n`;
* `Tp_modEq`, `T_modEq`: `T_k ≡ n + k (mod 2)`;
* `Tp_le_min`, `Tp_ge_max`, `Tp_succ_lt`: `T_k = n + k` for `k ≤ m`, `T_k = k − n` for
  `k ≥ M`, and `T` is strictly decreasing on `[m, M]`;
* `median_spec`, `median_eq_of`: characterisation of `𝐇`.
-/

namespace Whist

/-! ## Definitions -/

/-- The step for one card: `−1` if West holds it, `+1` if East does. -/
def stepOf (x : Bool) : Int := if x then -1 else 1

/-- The levels `[s, s + ξ_1, s + ξ_1 + ξ_2, …]` of the walk started at `s`. -/
def levelsFrom : Int → List Bool → List Int
  | s, [] => [s]
  | s, x :: xs => s :: levelsFrom (s + stepOf x) xs

/-- The bridge `X = [X_0, …, X_{2n}]` of a deal. -/
def bridge (d : List Bool) : List Int := levelsFrom 0 d

/-- Levels reached by the down-steps of the walk started at `s`, in order. -/
def downFrom : Int → List Bool → List Int
  | _, [] => []
  | s, true :: xs => (s - 1) :: downFrom (s - 1) xs
  | s, false :: xs => downFrom (s + 1) xs

/-- `[d_1, …, d_n]`: `d_i` is the level after the `i`-th down-step (West's `i`-th card). -/
def downLevels (d : List Bool) : List Int := downFrom 0 d

/-- `D_c`: the number of down-steps ending at level `c`. -/
def D (d : List Bool) (c : Int) : Nat := (downLevels d).count c

/-- `N_k = #{i : d_i ≥ k} = Σ_{c ≥ k} D_c`. -/
def N (d : List Bool) (k : Int) : Nat := (downLevels d).countP fun x => decide (k ≤ x)

/-- `m = min X` (the fold starts at `0 = X_0`, so this is the minimum of the bridge). -/
def pathMin (d : List Bool) : Int := (bridge d).foldr min 0

/-- `M = max X`. -/
def pathMax (d : List Bool) : Int := (bridge d).foldr max 0

/-- `T_k` through the path: `2 N_k − n + k`, for every integer `k`. -/
def Tp (n : Nat) (d : List Bool) (k : Int) : Int := 2 * (N d k : Int) - n + k

/-- The median level `𝐇 = max {k ∈ [m, M] : T_k ≥ 0}` (the fold starts at `m`, which is in
the set: `Tp_min_nonneg`). -/
def median (n : Nat) (d : List Bool) : Int :=
  ((intRange (pathMin d) (pathMax d)).filter fun k => decide (0 ≤ Tp n d k)).foldr max (pathMin d)

/-! ## Generic list facts -/

theorem mem_intRange {lo hi k : Int} : k ∈ intRange lo hi ↔ lo ≤ k ∧ k ≤ hi := by
  simp only [intRange, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; omega
  · intro h; exact ⟨(k - lo).toNat, by omega, by omega⟩

theorem foldr_min_le {a x : Int} : ∀ {l : List Int}, x ∈ l → l.foldr min a ≤ x
  | y :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (foldr_min_le h)

theorem foldr_max_ge {a x : Int} : ∀ {l : List Int}, x ∈ l → x ≤ l.foldr max a
  | y :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (foldr_max_ge h) (le_max_right _ _)

theorem foldr_min_mem (a : Int) : ∀ l : List Int, l.foldr min a = a ∨ l.foldr min a ∈ l
  | [] => .inl rfl
  | y :: l => by
    simp only [List.foldr_cons, List.mem_cons]
    rcases foldr_min_mem a l with h | h
    · rw [h]; omega
    · rw [min_def]; split
      · exact .inr (.inl rfl)
      · exact .inr (.inr h)

theorem foldr_max_mem (a : Int) : ∀ l : List Int, l.foldr max a = a ∨ l.foldr max a ∈ l
  | [] => .inl rfl
  | y :: l => by
    simp only [List.foldr_cons, List.mem_cons]
    rcases foldr_max_mem a l with h | h
    · rw [h]; omega
    · rw [max_def]; split
      · exact .inr (.inr h)
      · exact .inr (.inl rfl)

theorem countP_ge_split (k : Int) : ∀ l : List Int,
    l.countP (fun x => decide (k ≤ x)) = l.count k + l.countP (fun x => decide (k + 1 ≤ x))
  | [] => rfl
  | y :: l => by
    simp only [List.countP_cons, List.count_cons, countP_ge_split k l]
    by_cases h1 : k = y
    · subst h1; simp; omega
    · by_cases h2 : k + 1 ≤ y
      · simp [h2, show k ≤ y by omega, show y ≠ k from fun e => h1 e.symm]; omega
      · simp [h2, show ¬ k ≤ y by omega, show y ≠ k from fun e => h1 e.symm]

/-! ## Walk facts -/

theorem self_mem_levelsFrom (s : Int) : ∀ xs, s ∈ levelsFrom s xs
  | [] => List.mem_singleton_self _
  | _ :: _ => List.mem_cons_self

/-- The final level is `s + #East − #West`. -/
theorem end_mem_levelsFrom : ∀ (s : Int) (xs : List Bool),
    s + xs.count false - xs.count true ∈ levelsFrom s xs
  | s, [] => by simp [levelsFrom]
  | s, x :: xs => by
    have := end_mem_levelsFrom (s + stepOf x) xs
    cases x <;> simp only [levelsFrom, stepOf, List.count_cons] at this ⊢ <;>
      refine List.mem_cons_of_mem _ ?_ <;> simp at this ⊢ <;> convert this using 1 <;> omega

theorem levelsFrom_bounds : ∀ {s : Int} {xs : List Bool} {y : Int}, y ∈ levelsFrom s xs →
    s - xs.count true ≤ y ∧ y ≤ s + xs.count false
  | s, [], y, h => by simp [levelsFrom] at h; subst h; simp
  | s, x :: xs, y, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := levelsFrom_bounds h
      cases x <;> simp [stepOf] at this ⊢ <;> omega

theorem length_downFrom : ∀ (s : Int) (xs : List Bool), (downFrom s xs).length = xs.count true
  | _, [] => rfl
  | s, true :: xs => by simp [downFrom, length_downFrom (s - 1) xs]
  | s, false :: xs => by simp [downFrom, length_downFrom (s + 1) xs]

/-- A down-step ending at `c` starts at `c + 1`; both are levels of the walk. -/
theorem downFrom_mem_levels : ∀ {s : Int} {xs : List Bool} {c : Int}, c ∈ downFrom s xs →
    c ∈ levelsFrom s xs ∧ c + 1 ∈ levelsFrom s xs
  | _, [], _, h => by simp [downFrom] at h
  | s, true :: xs, c, h => by
    simp only [downFrom, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨List.mem_cons_of_mem _ ?_, ?_⟩
      · simpa [stepOf, Int.sub_eq_add_neg] using self_mem_levelsFrom (s - 1) xs
      · simp [levelsFrom]
    · have := downFrom_mem_levels h
      simp only [levelsFrom, stepOf, ite_true]
      exact ⟨List.mem_cons_of_mem _ (by simpa [Int.sub_eq_add_neg] using this.1),
        List.mem_cons_of_mem _ (by simpa [Int.sub_eq_add_neg] using this.2)⟩
  | s, false :: xs, c, h => by
    simp only [downFrom] at h
    have := downFrom_mem_levels h
    simp only [levelsFrom, stepOf]
    exact ⟨List.mem_cons_of_mem _ (by simpa using this.1),
      List.mem_cons_of_mem _ (by simpa using this.2)⟩

/-- Discrete intermediate values: a walk starting at `≥ k + 1` that reaches `≤ k` has a
down-step ending at `k`. -/
theorem mem_downFrom_of_cross {k : Int} : ∀ {s : Int} {xs : List Bool}, k + 1 ≤ s →
    (∃ y ∈ levelsFrom s xs, y ≤ k) → k ∈ downFrom s xs
  | s, [], hs, ⟨y, hy, hyk⟩ => by simp [levelsFrom] at hy; omega
  | s, x :: xs, hs, ⟨y, hy, hyk⟩ => by
    rcases List.mem_cons.1 hy with rfl | hy
    · omega
    · cases x
      · exact mem_downFrom_of_cross (s := s + 1) (by omega) ⟨y, by simpa [stepOf] using hy, hyk⟩
      · simp only [downFrom, List.mem_cons]
        by_cases e : k = s - 1
        · exact .inl e
        · exact .inr (mem_downFrom_of_cross (by omega)
            ⟨y, by simpa [stepOf, Int.sub_eq_add_neg] using hy, hyk⟩)

/-- A walk that visits `≥ k + 1` and ends at `≤ k` has a down-step ending at `k`. -/
theorem mem_downFrom_of_cross' {k : Int} : ∀ {s : Int} {xs : List Bool},
    (∃ y ∈ levelsFrom s xs, k + 1 ≤ y) → s + xs.count false - xs.count true ≤ k →
    k ∈ downFrom s xs
  | s, [], ⟨y, hy, hyk⟩, he => by simp [levelsFrom] at hy; simp at he; omega
  | s, x :: xs, ⟨y, hy, hyk⟩, he => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact mem_downFrom_of_cross hyk ⟨_, end_mem_levelsFrom y (x :: xs), he⟩
    · have ih := mem_downFrom_of_cross' (s := s + stepOf x) (xs := xs) ⟨y, hy, hyk⟩
        (by cases x <;> simp [stepOf] at he ⊢ <;> omega)
      cases x
      · simpa [downFrom, stepOf] using ih
      · simp only [downFrom, List.mem_cons]
        exact .inr (by simpa [stepOf, Int.sub_eq_add_neg] using ih)

/-! ## Facts about a deal's bridge -/

section Deal

variable {n : Nat} {d : List Bool}

theorem count_false_of_mem_deals (hd : d ∈ deals n) : d.count false = n := by
  have h := mem_deals.1 hd
  have := count_true_add_count_false d
  omega

theorem zero_mem_bridge (d : List Bool) : (0 : Int) ∈ bridge d := self_mem_levelsFrom 0 d

theorem pathMin_le {y : Int} (hy : y ∈ bridge d) : pathMin d ≤ y := foldr_min_le hy
theorem le_pathMax {y : Int} (hy : y ∈ bridge d) : y ≤ pathMax d := foldr_max_ge hy

theorem pathMin_mem (d : List Bool) : pathMin d ∈ bridge d := by
  rcases foldr_min_mem 0 (bridge d) with h | h
  · rw [pathMin, h]; exact zero_mem_bridge d
  · exact h

theorem pathMax_mem (d : List Bool) : pathMax d ∈ bridge d := by
  rcases foldr_max_mem 0 (bridge d) with h | h
  · rw [pathMax, h]; exact zero_mem_bridge d
  · exact h

theorem pathMin_nonpos (d : List Bool) : pathMin d ≤ 0 := pathMin_le (zero_mem_bridge d)
theorem pathMax_nonneg (d : List Bool) : 0 ≤ pathMax d := le_pathMax (zero_mem_bridge d)

/-- `−n ≤ m` and `M ≤ n`. -/
theorem pathMin_ge (hd : d ∈ deals n) : -(n : Int) ≤ pathMin d := by
  have := (levelsFrom_bounds (pathMin_mem d)).1
  rw [(mem_deals.1 hd).2] at this; omega

theorem pathMax_le (hd : d ∈ deals n) : pathMax d ≤ n := by
  have := (levelsFrom_bounds (pathMax_mem d)).2
  rw [count_false_of_mem_deals hd] at this; omega

theorem length_downLevels (hd : d ∈ deals n) : (downLevels d).length = n := by
  rw [downLevels, length_downFrom, (mem_deals.1 hd).2]

/-- Every `d_i` is at least `m`, and `d_i + 1 ≤ M`. -/
theorem downLevels_bounds {c : Int} (hc : c ∈ downLevels d) :
    pathMin d ≤ c ∧ c + 1 ≤ pathMax d :=
  ⟨pathMin_le (downFrom_mem_levels hc).1, le_pathMax (downFrom_mem_levels hc).2⟩

/-- Every edge between `m` and `M` is down-crossed: `D_k ≥ 1` for `m ≤ k < M`. -/
theorem D_pos (hd : d ∈ deals n) {k : Int} (h1 : pathMin d ≤ k) (h2 : k < pathMax d) :
    0 < D d k := by
  unfold D
  rw [List.count_pos_iff]
  by_cases hk : 0 ≤ k
  · -- from a visit of `M` to the end (level `0 ≤ k`)
    refine mem_downFrom_of_cross' ⟨_, pathMax_mem d, by omega⟩ ?_
    rw [count_false_of_mem_deals hd, (mem_deals.1 hd).2]; omega
  · -- from the start (level `0 ≥ k + 1`) to a visit of `m`
    exact mem_downFrom_of_cross (by omega) ⟨_, pathMin_mem d, h1⟩

theorem N_eq_D_add_N (d : List Bool) (k : Int) : N d k = D d k + N d (k + 1) :=
  countP_ge_split k _

theorem N_of_le_min (hd : d ∈ deals n) {k : Int} (hk : k ≤ pathMin d) : N d k = n := by
  rw [N, List.countP_eq_length.2, length_downLevels hd]
  intro c hc; have := (downLevels_bounds hc).1; simp; omega

theorem N_of_max_le {k : Int} (hk : pathMax d ≤ k) : N d k = 0 := by
  rw [N, List.countP_eq_zero]
  intro c hc; have := (downLevels_bounds hc).2; simp; omega

/-! ## The path `T` -/

/-- `T_k ≡ n + k (mod 2)`. -/
theorem Tp_modEq (n : Nat) (d : List Bool) (k : Int) : Tp n d k ≡ n + k [ZMOD 2] := by
  unfold Tp; rw [Int.modEq_iff_dvd]; exact ⟨-(N d k : Int) + n, by ring⟩

/-- `T_k = n + k` for `k ≤ m`. -/
theorem Tp_of_le_min (hd : d ∈ deals n) {k : Int} (hk : k ≤ pathMin d) : Tp n d k = n + k := by
  unfold Tp; rw [N_of_le_min hd hk]; omega

/-- `T_k = k − n` for `k ≥ M`. -/
theorem Tp_of_max_le {k : Int} (hk : pathMax d ≤ k) : Tp n d k = k - n := by
  unfold Tp; rw [N_of_max_le hk]; omega

/-- `T_{k+1} − T_k = 1 − 2 D_k`. -/
theorem Tp_succ (n : Nat) (d : List Bool) (k : Int) : Tp n d (k + 1) = Tp n d k + 1 - 2 * D d k := by
  unfold Tp; rw [N_eq_D_add_N d k]; push_cast; ring

/-- `T` is strictly decreasing on `[m, M]`. -/
theorem Tp_succ_lt (hd : d ∈ deals n) {k : Int} (h1 : pathMin d ≤ k) (h2 : k < pathMax d) :
    Tp n d (k + 1) < Tp n d k := by
  rw [Tp_succ]; have := D_pos hd h1 h2; omega

theorem Tp_anti (hd : d ∈ deals n) {a b : Int} (ha : pathMin d ≤ a) (hab : a ≤ b)
    (hb : b ≤ pathMax d) : Tp n d b ≤ Tp n d a := by
  obtain ⟨t, rfl⟩ : ∃ t : Nat, b = a + t := ⟨(b - a).toNat, by omega⟩
  induction t with
  | zero => simp
  | succ t ih =>
    have := Tp_succ_lt (n := n) hd (k := a + t) (by omega) (by push_cast at hb; omega)
    have := ih (by omega) (by push_cast at hb; omega)
    push_cast at this ⊢
    rw [← add_assoc]; omega

theorem Tp_strictAnti (hd : d ∈ deals n) {a b : Int} (ha : pathMin d ≤ a) (hab : a < b)
    (hb : b ≤ pathMax d) : Tp n d b < Tp n d a :=
  lt_of_le_of_lt (Tp_anti hd (by omega) (by omega) hb) (Tp_succ_lt hd ha (by omega))

theorem Tp_min_nonneg (hd : d ∈ deals n) : 0 ≤ Tp n d (pathMin d) := by
  rw [Tp_of_le_min hd le_rfl]; have := pathMin_ge hd; omega

/-! ## The median level `𝐇` -/

/-- `𝐇 ∈ [m, M]`, `T_𝐇 ≥ 0`, and `T_k < 0` for `𝐇 < k ≤ M`. -/
theorem median_spec (hd : d ∈ deals n) :
    pathMin d ≤ median n d ∧ median n d ≤ pathMax d ∧ 0 ≤ Tp n d (median n d) ∧
      ∀ k, median n d < k → k ≤ pathMax d → Tp n d k < 0 := by
  have hmM : pathMin d ≤ pathMax d := le_trans (pathMin_nonpos d) (pathMax_nonneg d)
  have hmem : ∀ k, k ∈ (intRange (pathMin d) (pathMax d)).filter
      (fun k => decide (0 ≤ Tp n d k)) ↔ (pathMin d ≤ k ∧ k ≤ pathMax d) ∧ 0 ≤ Tp n d k := by
    intro k; simp [mem_intRange]
  have hm : pathMin d ∈ (intRange (pathMin d) (pathMax d)).filter
      (fun k => decide (0 ≤ Tp n d k)) := (hmem _).2 ⟨⟨le_rfl, hmM⟩, Tp_min_nonneg hd⟩
  have hin : median n d ∈ (intRange (pathMin d) (pathMax d)).filter
      (fun k => decide (0 ≤ Tp n d k)) := by
    rcases foldr_max_mem (pathMin d) ((intRange (pathMin d) (pathMax d)).filter
      (fun k => decide (0 ≤ Tp n d k))) with h | h
    · unfold median; rw [h]; exact hm
    · exact h
  obtain ⟨⟨h1, h2⟩, h3⟩ := (hmem _).1 hin
  refine ⟨h1, h2, h3, fun k hk hkM => ?_⟩
  by_contra hneg
  have : k ≤ median n d := foldr_max_ge ((hmem k).2 ⟨⟨by omega, hkM⟩, by omega⟩)
  omega

/-- `𝐇` is the `k ∈ [m, M]` with `T_k ≥ 0` and (`k = M` or `T_{k+1} < 0`). -/
theorem median_eq_of (hd : d ∈ deals n) {k : Int} (h1 : pathMin d ≤ k) (h2 : k ≤ pathMax d)
    (h3 : 0 ≤ Tp n d k) (h4 : k = pathMax d ∨ Tp n d (k + 1) < 0) : median n d = k := by
  obtain ⟨s1, s2, s3, s4⟩ := median_spec (n := n) hd
  rcases lt_trichotomy (median n d) k with h | h | h
  · have := s4 k h h2; omega
  · exact h
  · rcases h4 with h4 | h4
    · omega
    · have := Tp_anti hd (a := k + 1) (b := median n d) (by omega) (by omega) s2; omega

/-- If `T_k = 0` for some `k ∈ [m, M]`, then `𝐇 = k`. -/
theorem median_eq_of_zero (hd : d ∈ deals n) {k : Int} (h1 : pathMin d ≤ k)
    (h2 : k ≤ pathMax d) (h3 : Tp n d k = 0) : median n d = k := by
  refine median_eq_of hd h1 h2 (by omega) ?_
  by_cases h : k = pathMax d
  · exact .inl h
  · exact .inr (by have := Tp_succ_lt (n := n) hd h1 (by omega); omega)

end Deal

/-! ## Lemma 1: Wästlund's `T_k` is `2N_k − n + k` -/

/-- `e_i`: for each West card (in order), the number of East cards below it, plus `e`. -/
def westE : Nat → List Bool → List Nat
  | _, [] => []
  | e, true :: xs => e :: westE e xs
  | e, false :: xs => westE (e + 1) xs

/-- `[x_1 − lo, x_2 − (lo + 1), …]`. -/
def subIdx : Int → List Nat → List Int
  | _, [] => []
  | lo, x :: l => ((x : Int) - lo) :: subIdx (lo + 1) l

/-- `Σ_t h (lo + t) l[t]`. -/
def idxSum (h : Int → Nat → Int) : Int → List Nat → Int
  | _, [] => 0
  | lo, x :: l => h lo x + idxSum h (lo + 1) l

theorem length_westE : ∀ (e : Nat) (xs : List Bool), (westE e xs).length = xs.count true
  | _, [] => rfl
  | e, true :: xs => by simp [westE, length_westE e xs]
  | e, false :: xs => by simp [westE, length_westE (e + 1) xs]

theorem westE_bounds : ∀ {e : Nat} {xs : List Bool} {x : Nat}, x ∈ westE e xs →
    e ≤ x ∧ x ≤ e + xs.count false
  | _, [], _, h => by simp [westE] at h
  | e, true :: xs, x, h => by
    simp only [westE, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := westE_bounds h; simp; omega
  | e, false :: xs, x, h => by
    have := westE_bounds (e := e + 1) h; simp; omega

theorem getD_mem {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [← List.getElem_eq_getD (h := h)]; exact List.getElem_mem h

theorem mem_cardsOf_ge {p : Bool} {s : Nat} {xs : List Bool} {c : Nat}
    (h : c ∈ cardsOf p s xs) : s ≤ c := (mem_cardsOf.1 h).1

/-- `E_{j+1} < W_{i+1}` iff at least `j + 1` East cards lie below `W_{i+1}`. -/
theorem cmp_westE : ∀ (xs : List Bool) (s e i j : Nat), i < xs.count true →
    j < xs.count false →
    ((cardsOf false s xs).getD j 0 < (cardsOf true s xs).getD i 0 ↔
      j + e < (westE e xs).getD i 0)
  | [], _, _, _, _, hi, _ => by simp at hi
  | true :: xs, s, e, i, j, hi, hj => by
    simp only [cardsOf, westE, ite_true, Bool.true_eq_false, ite_false]
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      have hj' : j < (cardsOf false (s + 1) xs).length := by
        rw [length_cardsOf]; simpa using hj
      have := mem_cardsOf_ge (getD_mem hj')
      omega
    | succ i =>
      simp only [List.getD_cons_succ]
      exact cmp_westE xs (s + 1) e i j (by simp at hi; omega) (by simpa using hj)
  | false :: xs, s, e, i, j, hi, hj => by
    simp only [cardsOf, westE, ite_true, Bool.false_eq_true, ite_false]
    have hi' : i < (cardsOf true (s + 1) xs).length := by rw [length_cardsOf]; simpa using hi
    cases j with
    | zero =>
      simp only [List.getD_cons_zero]
      have h1 := mem_cardsOf_ge (getD_mem hi')
      have h2 : i < (westE (e + 1) xs).length := by rw [length_westE]; simpa using hi
      have h3 := (westE_bounds (getD_mem h2)).1
      omega
    | succ j =>
      simp only [List.getD_cons_succ]
      rw [cmp_westE xs (s + 1) (e + 1) i j (by simpa using hi) (by simp at hj; omega)]
      omega

theorem downFrom_westE : ∀ (xs : List Bool) (e : Nat) (i : Int),
    downFrom ((e : Int) - i) xs = subIdx (i + 1) (westE e xs)
  | [], _, _ => rfl
  | true :: xs, e, i => by
    simp only [downFrom, westE, subIdx]
    have := downFrom_westE xs e (i + 1)
    rw [show (e : Int) - i - 1 = e - (i + 1) by ring, this]
  | false :: xs, e, i => by
    simp only [downFrom, westE]
    have := downFrom_westE xs (e + 1) i
    push_cast at this
    rw [show (e : Int) - i + 1 = e + 1 - i by ring, this]

theorem countP_subIdx (k : Int) : ∀ (lo : Int) (l : List Nat),
    ((subIdx lo l).countP (fun x => decide (k ≤ x)) : Int) =
      idxSum (fun i x => if k ≤ (x : Int) - i then 1 else 0) lo l
  | _, [] => rfl
  | lo, x :: l => by
    have ih := countP_subIdx k (lo + 1) l
    simp only [subIdx, idxSum, List.countP_cons]
    push_cast
    rw [ih]
    by_cases h : k ≤ (x : Int) - lo
    · simp [h]; omega
    · simp [h]

theorem sumFrom_congr {f g : Int → Int} : ∀ {lo : Int} {c : Nat},
    (∀ i, lo ≤ i → i < lo + c → f i = g i) → sumFrom f lo c = sumFrom g lo c
  | _, 0, _ => rfl
  | lo, c + 1, h => by
    simp only [sumFrom]
    rw [h lo le_rfl (by omega), sumFrom_congr (fun i h1 h2 => h i (by omega) (by omega))]

theorem sumFrom_idxSum (h : Int → Nat → Int) : ∀ (lo : Int) (l : List Nat),
    sumFrom (fun i => h i (l.getD (i - lo).toNat 0)) lo l.length = idxSum h lo l
  | _, [] => rfl
  | lo, x :: l => by
    simp only [List.length_cons, sumFrom, idxSum, sub_self, Int.toNat_zero,
      List.getD_cons_zero]
    rw [← sumFrom_idxSum h (lo + 1) l]
    congr 1
    apply sumFrom_congr
    intro i h1 _
    rw [show (i - lo).toNat = (i - (lo + 1)).toNat + 1 by omega, List.getD_cons_succ]

/-- `#{i ∈ [lo, lo + c) : b < i}`. -/
theorem sumFrom_gt (b : Int) : ∀ (lo : Int) (c : Nat),
    sumFrom (fun i => if b < i then 1 else 0) lo c = max 0 (min (c : Int) (lo + c - 1 - b))
  | _, 0 => by simp [sumFrom]
  | lo, c + 1 => by
    simp only [sumFrom, sumFrom_gt b (lo + 1) c]
    split <;> push_cast <;> omega

/-- `#{i ∈ [lo, lo + c) : i < b}`. -/
theorem sumFrom_lt (b : Int) : ∀ (lo : Int) (c : Nat),
    sumFrom (fun i => if i < b then 1 else 0) lo c = max 0 (min (c : Int) (b - lo))
  | _, 0 => by simp [sumFrom]
  | lo, c + 1 => by
    simp only [sumFrom, sumFrom_lt b (lo + 1) c]
    split <;> push_cast <;> omega

/-- The diagonal entry `A_{i,i+k}` in terms of `x = e_i`. -/
def diagEntry (n : Nat) (k : Int) (i : Int) (x : Nat) : Int :=
  if 1 ≤ i + k ∧ i + k ≤ n then (if i + k - 1 < (x : Int) then 1 else -1) else 0

theorem idxSum_diagEntry (n : Nat) (k : Int) : ∀ (lo : Int) (l : List Nat), (∀ x ∈ l, x ≤ n) →
    idxSum (diagEntry n k) lo l =
      2 * idxSum (fun i x => if k ≤ (x : Int) - i then 1 else 0) lo l - l.length
      + sumFrom (fun i => if (n : Int) - k < i then 1 else 0) lo l.length
      - sumFrom (fun i => if i < 1 - k then 1 else 0) lo l.length
  | _, [], _ => by simp [idxSum, sumFrom]
  | lo, x :: l, hl => by
    have ih := idxSum_diagEntry n k (lo + 1) l (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have hx := hl x List.mem_cons_self
    simp only [idxSum, sumFrom, List.length_cons, ih, diagEntry]
    push_cast
    split_ifs <;> omega

/-- **Lemma 1.** For a deal `d` of size `n` and `|k| ≤ n`, Wästlund's diagonal sum is
`T_k = 2 N_k − n + k`. -/
theorem T_eq_Tp {n : Nat} {d : List Bool} (hd : d ∈ deals n) {k : Int}
    (hk1 : -(n : Int) ≤ k) (hk2 : k ≤ n) : T n d k = Tp n d k := by
  have hct := (mem_deals.1 hd).2
  have hcf := count_false_of_mem_deals hd
  have hlen : (westE 0 d).length = n := by rw [length_westE, hct]
  -- Each in-range entry, through `e_i`.
  have hA : ∀ i : Int, 1 ≤ i → i < 1 + n →
      A n d i (i + k) = diagEntry n k i ((westE 0 d).getD (i - 1).toNat 0) := by
    intro i h1 h2
    unfold A diagEntry
    by_cases hr : 1 ≤ i + k ∧ i + k ≤ n
    · have hc : eCard d (i + k) < wCard d i ↔
          (i + k - 1).toNat < (westE 0 d).getD (i - 1).toNat 0 := by
        have := cmp_westE d 1 0 (i - 1).toNat (i + k - 1).toNat (by omega) (by omega)
        rw [add_zero] at this; exact this
      rw [ite_eq_left ⟨h1, by omega, hr.1, hr.2⟩, ite_eq_left hr]
      by_cases hlt : eCard d (i + k) < wCard d i
      · rw [ite_eq_left hlt, ite_eq_left (by have := hc.1 hlt; omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by intro h; exact hlt (hc.2 (by omega)))]
    · rw [ite_eq_right (by omega), ite_eq_right hr]
  have hT : T n d k = idxSum (diagEntry n k) 1 (westE 0 d) := by
    unfold T isum
    rw [← sumFrom_idxSum, hlen, show ((n : Int) + 1 - 1).toNat = n by omega]
    exact sumFrom_congr fun i h1 h2 => hA i h1 h2
  have hN : (N d k : Int) = idxSum (fun i x => if k ≤ (x : Int) - i then 1 else 0) 1 (westE 0 d) := by
    have h0 := downFrom_westE d 0 0
    simp only [Nat.cast_zero, sub_zero, zero_add] at h0
    rw [N, downLevels, h0, countP_subIdx]
  rw [hT, idxSum_diagEntry n k 1 _ (fun x hx => by have := westE_bounds hx; omega), hlen,
    sumFrom_gt, sumFrom_lt, Tp, hN]
  omega

/-- `T_k ≡ n + k (mod 2)` for Wästlund's diagonal sums, `|k| ≤ n`. -/
theorem T_modEq {n : Nat} {d : List Bool} (hd : d ∈ deals n) {k : Int}
    (hk1 : -(n : Int) ≤ k) (hk2 : k ≤ n) : T n d k ≡ n + k [ZMOD 2] := by
  rw [T_eq_Tp hd hk1 hk2]; exact Tp_modEq n d k

end Whist
