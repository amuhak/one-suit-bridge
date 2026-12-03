import Whist.W91.Lib

/-!
# Theorem 8.2: the normal strategy secures `H̲` for West

Wästlund pp. 13–15. `P82Lead`: Case 1 (West on lead, normal lead; 1A East wins, 1B East holds
up). `P82Second`: Cases 2–3 (East on lead).

Method. Each row `p` of `A` is `+1` up to a column `C p` (`Prof`); `T_k = 2 N_k − n + k` with
`N_k = #{p : k ≤ C p − p}` (`prof_T`). Deleting a row and a column changes `C p − p` in a
controlled way (`prof_del`), which gives lower bounds on `T'_k` (`T_ge`, `TA`, `TB`, `TC2`,
`TC3`) and hence on `H̲'` (`HL_A`, `HL_B`, `HL2`, `HL3`).
-/

namespace Whist
namespace W91
namespace P82

/-! ## `sumFrom` toolkit -/

theorem sumFrom_add_fun (f g : Int → Int) : ∀ (lo : Int) (c : Nat),
    sumFrom (fun p => f p + g p) lo c = sumFrom f lo c + sumFrom g lo c
  | _, 0 => by simp [sumFrom]
  | lo, c + 1 => by
    simp only [sumFrom]
    rw [sumFrom_add_fun f g (lo + 1) c]; ring

theorem sumFrom_mul_fun (b : Int) (f : Int → Int) : ∀ (lo : Int) (c : Nat),
    sumFrom (fun p => b * f p) lo c = b * sumFrom f lo c
  | _, 0 => by simp [sumFrom]
  | lo, c + 1 => by
    simp only [sumFrom]
    rw [sumFrom_mul_fun b f (lo + 1) c]; ring

theorem sumFrom_const (b : Int) : ∀ (lo : Int) (c : Nat), sumFrom (fun _ => b) lo c = b * c
  | _, 0 => by simp [sumFrom]
  | lo, c + 1 => by
    simp only [sumFrom]
    rw [sumFrom_const b (lo + 1) c]; push_cast; ring

theorem sumFrom_mono {f g : Int → Int} : ∀ {lo : Int} {c : Nat},
    (∀ p, lo ≤ p → p < lo + c → f p ≤ g p) → sumFrom f lo c ≤ sumFrom g lo c
  | _, 0, _ => by simp [sumFrom]
  | lo, c + 1, h => by
    simp only [sumFrom]
    have h1 := h lo le_rfl (by push_cast; omega)
    have h2 := sumFrom_mono (f := f) (g := g) (lo := lo + 1) (c := c)
      (fun p hp1 hp2 => h p (by omega) (by push_cast; omega))
    omega

/-- Delete one term of a sum, reindexing the terms after it. -/
theorem sumFrom_del (h : Int → Int) {n : Nat} {i : Int} (hi1 : 1 ≤ i) (hi2 : i ≤ (n : Int) + 1) :
    sumFrom (fun p => h (if p < i then p else p + 1)) 1 n = sumFrom h 1 (n + 1) - h i := by
  obtain ⟨a, ha⟩ : ∃ a : Nat, (a : Int) = i - 1 := ⟨(i - 1).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : Nat, n = a + b := ⟨n - a, by omega⟩
  subst hb
  have hi : i = 1 + a := by omega
  rw [show a + b + 1 = a + (b + 1) by omega, sumFrom_add, sumFrom_add]
  have e1 : sumFrom (fun p => h (if p < i then p else p + 1)) 1 a = sumFrom h 1 a := by
    apply sumFrom_congr
    intro p hp1 hp2
    simp [show p < i by omega]
  have e2 : sumFrom (fun p => h (if p < i then p else p + 1)) (1 + a) b
      = sumFrom h (1 + a + 1) b := by
    rw [sumFrom_shift h 1 (1 + a) b]
    apply sumFrom_congr
    intro p hp1 hp2
    simp [show ¬ p < i by omega]
  rw [e1, e2]
  simp only [sumFrom]
  rw [hi]
  ring


/-! ## Row profiles: `A p q = 1 ↔ q ≤ C p` -/

def Prof (m : Nat) (d : List Bool) (C : Int → Int) : Prop :=
  ∀ p : Int, 1 ≤ p → p ≤ m → 0 ≤ C p ∧ C p ≤ m ∧
    ∀ q : Int, 1 ≤ q → q ≤ m → (A m d p q = 1 ↔ q ≤ C p)

theorem exists_prof {m : Nat} {d : List Bool} (hd : d ∈ deals m) : ∃ C : Int → Int, Prof m d C := by
  have key : ∀ p : Int, ∃ c : Int, 1 ≤ p → p ≤ m →
      (0 ≤ c ∧ c ≤ m ∧ ∀ q : Int, 1 ≤ q → q ≤ m → (A m d p q = 1 ↔ q ≤ c)) := by
    intro p
    by_cases hp : 1 ≤ p ∧ p ≤ m
    · classical
      have hex : ∃ c : Nat, c ≤ m ∧ ∀ q : Int, 1 ≤ q → q ≤ m → (c : Int) < q → A m d p q = -1 :=
        ⟨m, le_rfl, fun q _ hq3 hq4 => by omega⟩
      refine ⟨(Nat.find hex : Int), fun _ _ => ?_⟩
      obtain ⟨hc1, hc2⟩ := Nat.find_spec hex
      have hup : ∀ q : Int, 1 ≤ q → q ≤ m → (Nat.find hex : Int) < q → A m d p q = -1 := hc2
      have hone : ∀ q : Int, 1 ≤ q → q ≤ Nat.find hex → A m d p q = 1 := by
        intro q hq1 hq2
        have hpos : 0 < Nat.find hex := by omega
        have hmin := Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos)
        simp only [not_and, not_forall] at hmin
        obtain ⟨q0, hq01, hq02, hq03, hq04⟩ := hmin (by omega)
        have hcast : ((Nat.find hex - 1 : Nat) : Int) = (Nat.find hex : Int) - 1 := by omega
        rw [hcast] at hq03
        have hq0 : A m d p q0 = 1 := by
          rcases A_pm hd hp.1 hp.2 hq01 hq02 with h | h
          · exact h
          · exact absurd h hq04
        have hq0c : q0 = Nat.find hex := by
          by_contra hne
          have := hup q0 hq01 hq02 (by omega)
          omega
        subst hq0c
        exact A_mono hd hp.1 le_rfl hp.2 hq1 hq2 (by omega) hq0
      refine ⟨by omega, by omega, fun q hq1 hq2 => ⟨fun h => ?_, fun h => hone q hq1 h⟩⟩
      by_contra hlt
      have := hup q hq1 hq2 (by omega)
      omega
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose C hC using key
  exact ⟨C, fun p h1 h2 => hC p h1 h2⟩

theorem prof_T {m : Nat} {d : List Bool} (hd : d ∈ deals m) {C : Int → Int} (hC : Prof m d C)
    {k : Int} (hk1 : -(m : Int) ≤ k) (hk2 : k ≤ m) :
    T m d k = 2 * sumFrom (fun p => if k ≤ C p - p then (1 : Int) else 0) 1 m - m + k := by
  unfold T isum
  rw [show ((m : Int) + 1 - 1).toNat = m by omega]
  have hterm : ∀ p : Int, 1 ≤ p → p < 1 + (m : Int) →
      A m d p (p + k) + (if p < 1 - k then (1 : Int) else 0)
        = (2 * (if k ≤ C p - p then (1 : Int) else 0) + (-1)) +
          (if (m : Int) - k < p then (1 : Int) else 0) := by
    intro p hp1 hp2
    obtain ⟨h0, h1, h2⟩ := hC p hp1 (by omega)
    by_cases hq : 1 ≤ p + k ∧ p + k ≤ m
    · have hiff := h2 (p + k) hq.1 hq.2
      rcases A_pm hd hp1 (by omega) hq.1 hq.2 with h | h <;> rw [h] at hiff ⊢ <;>
        split_ifs <;> omega
    · rw [A_out (by omega)]
      split_ifs <;> omega
  have e1 : sumFrom (fun p => A m d p (p + k) + (if p < 1 - k then (1 : Int) else 0)) 1 m
      = sumFrom (fun p => (2 * (if k ≤ C p - p then (1 : Int) else 0) + (-1)) +
          (if (m : Int) - k < p then (1 : Int) else 0)) 1 m :=
    sumFrom_congr (fun p h1 h2 => hterm p h1 (by omega))
  rw [sumFrom_add_fun (fun p => A m d p (p + k)) (fun p => if p < 1 - k then (1 : Int) else 0),
    sumFrom_add_fun (fun p => 2 * (if k ≤ C p - p then (1 : Int) else 0) + (-1))
      (fun p => if (m : Int) - k < p then (1 : Int) else 0),
    sumFrom_add_fun (fun p => 2 * (if k ≤ C p - p then (1 : Int) else 0)) (fun _ => (-1)),
    sumFrom_mul_fun 2 (fun p => if k ≤ C p - p then (1 : Int) else 0), sumFrom_const,
    sumFrom_gt, sumFrom_lt] at e1
  have : max 0 (min (m : Int) (1 + m - 1 - (m - k))) = max 0 k := by
    rcases le_total 0 k with h | h <;> simp [h, min_def, max_def] <;> split_ifs <;> omega
  have : max 0 (min (m : Int) (1 - k - 1)) = max 0 (-k) := by
    rcases le_total 0 k with h | h <;> simp [h, min_def, max_def] <;> split_ifs <;> omega
  omega


/-! ## Profile of the remaining deal -/

/-- Position of row `p` of `d'` inside `d`, once row `i` is deleted. -/
def sg (i p : Int) : Int := if p < i then p else p + 1

theorem prof_del {n : Nat} {d d' : List Bool} {i j : Int} (hdel : IsDel n d d' i j)
    {C C' : Int → Int} (hC : Prof (n + 1) d C) (hC' : Prof n d' C') {p : Int} (hp1 : 1 ≤ p)
    (hp2 : p ≤ n) :
    C' p = C (sg i p) - (if j ≤ C (sg i p) then 1 else 0) := by
  have hj1 := hdel.j1
  have hj2 := hdel.j2
  obtain ⟨c0, c1, c2⟩ := hC' p hp1 hp2
  obtain ⟨b0, b1, b2⟩ := hC (sg i p) (by unfold sg; split_ifs <;> omega)
    (by have := hdel.i2; unfold sg; split_ifs <;> omega)
  have key : ∀ q : Int, 1 ≤ q → q ≤ n →
      (q ≤ C' p ↔ q ≤ C (sg i p) - (if j ≤ C (sg i p) then 1 else 0)) := by
    intro q hq1 hq2
    rw [← c2 q hq1 hq2, hdel.entry p q hp1 hp2 hq1 hq2]
    show A (n + 1) d (sg i p) (if q < j then q else q + 1) = 1 ↔ _
    have hs : 1 ≤ (if q < j then q else q + 1) ∧ (if q < j then q else q + 1) ≤ (n + 1 : Nat) := by
      have := hdel.j1; split_ifs <;> push_cast <;> omega
    rw [b2 _ hs.1 hs.2]
    split_ifs <;> omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (key (C' p + 1) (by omega) (by split_ifs at hlt <;> omega)).2 (by omega)
    omega
  · have := (key (C (sg i p) - (if j ≤ C (sg i p) then 1 else 0) + 1) (by split_ifs <;> omega)
      (by split_ifs at hgt <;> omega)).1 (by omega)
    omega

/-- Number of rows `p ∈ [1, m]` with `k ≤ e p`. -/
def Nc (m : Nat) (e : Int → Int) (k : Int) : Int :=
  sumFrom (fun p => if k ≤ e p then (1 : Int) else 0) 1 m

theorem Nc_del {n : Nat} (e : Int → Int) (k : Int) {i : Int} (hi1 : 1 ≤ i)
    (hi2 : i ≤ (n : Int) + 1) :
    Nc n (fun p => e (sg i p)) k = Nc (n + 1) e k - (if k ≤ e i then 1 else 0) :=
  sumFrom_del (fun p => if k ≤ e p then (1 : Int) else 0) hi1 hi2

theorem Nc_mono {m : Nat} {e e' : Int → Int} (k : Int)
    (h : ∀ p : Int, 1 ≤ p → p ≤ (m : Int) → e p ≤ e' p) : Nc m e k ≤ Nc m e' k := by
  apply sumFrom_mono
  intro p h1 h2
  have := h p h1 (by omega)
  split_ifs <;> omega

theorem Nc_shift {m : Nat} (e : Int → Int) (s k : Int) :
    Nc m (fun p => e p + s) k = Nc m e (k - s) := by
  unfold Nc
  apply sumFrom_congr
  intro p _ _
  beta_reduce
  split_ifs <;> omega

/-- Lower bound for the diagonal sum of the remaining deal in terms of the row profile of `d`. -/
theorem T_ge {n : Nat} {d d' : List Bool} {i j : Int} (hdel : IsDel n d d' i j)
    {C' : Int → Int} (hC' : Prof n d' C') {k : Int} (hk1 : -(n : Int) ≤ k) (hk2 : k ≤ n)
    (g : Int → Int) (hg : ∀ p : Int, 1 ≤ p → p ≤ (n : Int) → g (sg i p) ≤ C' p - p) :
    2 * Nc (n + 1) g k - 2 * (if k ≤ g i then 1 else 0) - n + k ≤ T n d' k := by
  have h1 := Nc_del g k hdel.i1 hdel.i2
  have h2 := Nc_mono (m := n) (e := fun p => g (sg i p)) (e' := fun p => C' p - p) k hg
  have h3 := prof_T hdel.mem' hC' hk1 hk2
  unfold Nc at h1 h2 ⊢
  beta_reduce at h1 h2
  omega


theorem Nc_shift_neg {m : Nat} (e : Int → Int) (k : Int) :
    Nc m (fun p => e p - 1) k = Nc m e (k + 1) := by
  unfold Nc
  apply sumFrom_congr
  intro p _ _
  beta_reduce
  split_ifs <;> omega

theorem Nc_shift_pos {m : Nat} (e : Int → Int) (k : Int) :
    Nc m (fun p => e p + 1) k = Nc m e (k - 1) := by
  unfold Nc
  apply sumFrom_congr
  intro p _ _
  beta_reduce
  split_ifs <;> omega

theorem T_Nc {m : Nat} {d : List Bool} (hd : d ∈ deals m) {C : Int → Int} (hC : Prof m d C)
    {k : Int} (hk1 : -(m : Int) ≤ k) (hk2 : k ≤ m) :
    T m d k = 2 * Nc m (fun p => C p - p) k - m + k := prof_T hd hC hk1 hk2

theorem T_nonneg_of {m : Nat} {d : List Bool} {k : Int}
    (h : ∀ p : Int, 1 ≤ p → p ≤ (m : Int) → 0 ≤ A m d p (p + k)) : 0 ≤ T m d k := by
  unfold T isum
  rw [show ((m : Int) + 1 - 1).toNat = m by omega]
  have := sumFrom_mono (f := fun _ => (0 : Int)) (g := fun p => A m d p (p + k)) (lo := 1) (c := m)
    (fun p h1 h2 => h p h1 (by omega))
  rw [sumFrom_const] at this
  simpa using this

/-- West wins by leading `i`; East takes the trick with `j'`.  `T'_k ≥ 0` whenever `T_k ≥ 0`. -/
theorem TA {n : Nat} {d d' : List Bool} {i j j' : Int} (hd : d ∈ deals (n + 1))
    (hdel : IsDel n d d' i j') (he : A (n + 1) d i j' = -1)
    (M1 : A (n + 1) d i j = -1) (hj1 : 1 ≤ j) (hj2 : j ≤ (n : Int) + 1)
    (M2 : ∀ p q : Int, 1 ≤ p → p ≤ (n : Int) + 1 → 1 ≤ q → q ≤ (n : Int) + 1 →
      q - p < j - i → A (n + 1) d p q = 1)
    {k : Int} (hk1 : -(n : Int) ≤ k) (hk2 : k ≤ n) (hT : 0 ≤ T (n + 1) d k) :
    0 ≤ T n d' k := by
  have hi1 := hdel.i1
  have hi2 := hdel.i2
  have hj'1 := hdel.j1
  have hj'2 := hdel.j2
  have hjj : j ≤ j' := by
    by_contra hlt
    have h1 : A (n + 1) d i (j - 1) = 1 := by
      have := M2 i (j - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact this
    have := A_mono hd (i := i) (j := j - 1) (i' := i) (j' := j') (by omega) le_rfl (by omega)
      (by omega) (by omega) (by omega) h1
    omega
  by_cases hk : j - i ≤ k
  · obtain ⟨C, hC⟩ := exists_prof hd
    obtain ⟨C', hC'⟩ := exists_prof hdel.mem'
    have hCi : C i < j := by
      by_contra hlt
      have := ((hC i (by omega) (by omega)).2.2 j (by omega) (by omega)).2 (by omega)
      omega
    have hg : ∀ p : Int, 1 ≤ p → p ≤ (n : Int) → (C (sg i p) - sg i p) ≤ C' p - p := by
      intro p hp1 hp2
      rw [prof_del hdel hC hC' hp1 hp2]
      by_cases hpi : p < i
      · have hs : sg i p = p := by unfold sg; simp [hpi]
        rw [hs]
        have : ¬ j' ≤ C p := by
          intro hle
          have h1 := ((hC p (by omega) (by omega)).2.2 j' (by omega) (by omega)).2 hle
          have : A (n + 1) d i j' = 1 := A_mono hd hp1 (by omega) (by omega) (by omega) le_rfl
            (by omega) h1
          omega
        simp [this]
      · have hs : sg i p = p + 1 := by unfold sg; simp [hpi]
        rw [hs]
        split_ifs <;> omega
    have h1 := T_ge hdel hC' hk1 hk2 (fun p => C p - p) hg
    have h2 := T_Nc hd hC (k := k) (by omega) (by omega)
    have h3 : ¬ k ≤ C i - i := by omega
    simp only [h3, ite_false] at h1
    omega
  · apply T_nonneg_of
    intro p hp1 hp2
    by_cases hq : 1 ≤ p + k ∧ p + k ≤ n
    · rw [hdel.entry p (p + k) hp1 hp2 hq.1 hq.2]
      have := M2 (if p < i then p else p + 1) (if p + k < j' then p + k else p + k + 1)
        (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
        (by split_ifs <;> omega) (by split_ifs <;> omega)
      omega
    · rw [A_out (by omega)]

/-- Hold-up: `T'_k ≥ 0` whenever `T_{k+1} ≥ 0`. -/
theorem TB {n : Nat} {d d' : List Bool} {i j j' : Int} (hd : d ∈ deals (n + 1))
    (hdel : IsDel n d d' i j')
    (M1 : A (n + 1) d i j = -1) (hj1 : 1 ≤ j) (hj2 : j ≤ (n : Int) + 1)
    (M2 : ∀ p q : Int, 1 ≤ p → p ≤ (n : Int) + 1 → 1 ≤ q → q ≤ (n : Int) + 1 →
      q - p < j - i → A (n + 1) d p q = 1)
    {k : Int} (hk1 : -(n : Int) ≤ k) (hk2 : k ≤ n) (hT : 0 ≤ T (n + 1) d (k + 1)) :
    0 ≤ T n d' k := by
  have hi1 := hdel.i1
  have hi2 := hdel.i2
  have hj'1 := hdel.j1
  have hj'2 := hdel.j2
  by_cases hk : j - i - 1 ≤ k
  · obtain ⟨C, hC⟩ := exists_prof hd
    obtain ⟨C', hC'⟩ := exists_prof hdel.mem'
    have hCi : C i < j := by
      by_contra hlt
      have := ((hC i (by omega) (by omega)).2.2 j (by omega) (by omega)).2 (by omega)
      omega
    have hg : ∀ p : Int, 1 ≤ p → p ≤ (n : Int) → (C (sg i p) - sg i p - 1) ≤ C' p - p := by
      intro p hp1 hp2
      rw [prof_del hdel hC hC' hp1 hp2]
      unfold sg
      split_ifs <;> omega
    have h1 := T_ge hdel hC' hk1 hk2 (fun p => C p - p - 1) hg
    have h2 := T_Nc hd hC (k := k + 1) (by omega) (by omega)
    have h3 := Nc_shift_neg (m := n + 1) (fun p => C p - p) k
    have h4 : ¬ k ≤ C i - i - 1 := by omega
    unfold Nc at h3
    beta_reduce at h1 h3
    simp only [h4, ite_false] at h1
    unfold Nc at h1 h2
    push_cast at h1 h2
    omega
  · apply T_nonneg_of
    intro p hp1 hp2
    by_cases hq : 1 ≤ p + k ∧ p + k ≤ n
    · rw [hdel.entry p (p + k) hp1 hp2 hq.1 hq.2]
      have := M2 (if p < i then p else p + 1) (if p + k < j' then p + k else p + k + 1)
        (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
        (by split_ifs <;> omega) (by split_ifs <;> omega)
      omega
    · rw [A_out (by omega)]


/-- East leads a card West cannot beat; West plays his smallest card. -/
theorem TC2 {n : Nat} {d d' : List Bool} {j : Int} (hd : d ∈ deals (n + 1))
    (hdel : IsDel n d d' 1 j) (hcol : A (n + 1) d (n + 1) j = -1)
    {k : Int} (hk1 : -(n : Int) ≤ k) (hk2 : k ≤ n) : T (n + 1) d (k - 1) ≤ T n d' k := by
  have hj1 := hdel.j1
  have hj2 := hdel.j2
  obtain ⟨C, hC⟩ := exists_prof hd
  obtain ⟨C', hC'⟩ := exists_prof hdel.mem'
  have hg : ∀ p : Int, 1 ≤ p → p ≤ (n : Int) → (C (sg 1 p) - sg 1 p + 1) ≤ C' p - p := by
    intro p hp1 hp2
    rw [prof_del hdel hC hC' hp1 hp2]
    have hs : sg 1 p = p + 1 := by unfold sg; simp; omega
    rw [hs]
    have : ¬ j ≤ C (p + 1) := by
      intro hle
      have h1 := ((hC (p + 1) (by omega) (by omega)).2.2 j (by omega) (by omega)).2 hle
      have : A (n + 1) d (n + 1) j = 1 := A_mono hd (by omega) (by omega) (by omega) (by omega)
        le_rfl (by omega) h1
      omega
    simp only [this, ite_false]
    omega
  have h1 := T_ge hdel hC' hk1 hk2 (fun p => C p - p + 1) hg
  have h2 := T_Nc hd hC (k := k - 1) (by omega) (by omega)
  have h3 := Nc_shift_pos (m := n + 1) (fun p => C p - p) k
  beta_reduce at h1 h3
  split_ifs at h1 <;> push_cast at h2 <;> omega

/-- West wins with the cheapest winning card `i`. -/
theorem TC3 {n : Nat} {d d' : List Bool} {i j : Int} (hd : d ∈ deals (n + 1))
    (hdel : IsDel n d d' i j) (hi : A (n + 1) d i j = 1)
    (hmin : ∀ p : Int, 1 ≤ p → p < i → A (n + 1) d p j = -1)
    {k : Int} (hk1 : -(n : Int) ≤ k) (hk2 : k ≤ n) : T (n + 1) d k - 1 ≤ T n d' k := by
  have hi1 := hdel.i1
  have hi2 := hdel.i2
  have hj1 := hdel.j1
  have hj2 := hdel.j2
  obtain ⟨C, hC⟩ := exists_prof hd
  obtain ⟨C', hC'⟩ := exists_prof hdel.mem'
  have hg : ∀ p : Int, 1 ≤ p → p ≤ (n : Int) → (C (sg i p) - sg i p) ≤ C' p - p := by
    intro p hp1 hp2
    rw [prof_del hdel hC hC' hp1 hp2]
    by_cases hpi : p < i
    · have hs : sg i p = p := by unfold sg; simp [hpi]
      rw [hs]
      have : ¬ j ≤ C p := by
        intro hle
        have h1 := ((hC p (by omega) (by omega)).2.2 j (by omega) (by omega)).2 hle
        have := hmin p hp1 hpi
        omega
      simp [this]
    · have hs : sg i p = p + 1 := by unfold sg; simp [hpi]
      rw [hs]
      have : j ≤ C (p + 1) := by
        have h1 : A (n + 1) d (p + 1) j = 1 :=
          A_mono hd hdel.i1 (by omega) (by omega) hj1 le_rfl hj2 hi
        exact ((hC (p + 1) (by omega) (by omega)).2.2 j hj1 hj2).1 h1
      simp only [this, ite_true]
      omega
  have h1 := T_ge hdel hC' hk1 hk2 (fun p => C p - p) hg
  have h2 := T_Nc hd hC (k := k) (by omega) (by omega)
  beta_reduce at h1
  split_ifs at h1 <;> push_cast at h2 <;> omega

/-! ## `H̲` bounds -/

theorem Hlo_ge {n : Nat} {d' : List Bool} (hd' : d' ∈ deals n) {k : Int} (hk : k < n)
    (h : -(n : Int) < k → 0 ≤ T n d' k) : k ≤ Hlo n d' := by
  by_cases hk1 : -(n : Int) < k
  · exact le_Hlo_of_T_nonneg hd' hk1 hk (h hk1)
  · have := (Hbars_bounds hd').1
    omega

theorem Hlo_le_H {n : Nat} {d' : List Bool} (hd' : d' ∈ deals n) : Hlo n d' ≤ H n d' := by
  have := (Hlo_le_Hhi hd').1
  rcases H_mem n d' with h | h <;> omega

theorem Hlo_le_sub {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1))
    (hN : A (n + 1) d 1 (n + 1) = -1) : Hlo (n + 1) d ≤ n - 1 := by
  have hb := Hbars_bounds hd
  by_contra hlt
  have h1 : Hlo (n + 1) d = n ∨ Hlo (n + 1) d = n + 1 := by push_cast at hb; omega
  rcases h1 with h1 | h1
  · have h2 := T_Hlo_nonneg hd (by omega) (by omega)
    have h3 := @T_top (n + 1) d (by omega)
    have e : ((n + 1 : Nat) : Int) - 1 = n := by push_cast; ring
    rw [e] at h3
    have hN' : A (n + 1) d 1 ((n + 1 : Nat) : Int) = -1 := by push_cast; exact hN
    rw [h1, h3, hN'] at h2
    omega
  · have := (Hlo_eq_n_iff hd (by omega)).1 (by push_cast; omega)
    push_cast at this
    omega


theorem HLall {n : Nat} {d d' : List Bool} {i j : Int}
    (hN : A (n + 1) d 1 (n + 1) = 1) (hdel : IsDel n d d' i j) : Hlo n d' = n := by
  have hb := Hbars_bounds hdel.mem'
  by_cases hn : n = 0
  · subst hn; simp at hb ⊢; omega
  · apply (Hlo_eq_n_iff hdel.mem' (by omega)).2
    have hi1 := hdel.i1
    have hi2 := hdel.i2
    have hj1 := hdel.j1
    have hj2 := hdel.j2
    rw [hdel.entry 1 n le_rfl (by omega) (by omega) le_rfl]
    have hN' : A (n + 1) d 1 ((n + 1 : Nat) : Int) = 1 := by push_cast; exact hN
    exact A_mono hdel.mem le_rfl (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega) (by split_ifs <;> omega) le_rfl hN'


theorem HL_A {n : Nat} {d d' : List Bool} {i j j' : Int} (hd : d ∈ deals (n + 1))
    (hN : A (n + 1) d 1 (n + 1) = -1) (hdel : IsDel n d d' i j') (he : A (n + 1) d i j' = -1)
    (M1 : A (n + 1) d i j = -1) (hj1 : 1 ≤ j) (hj2 : j ≤ (n : Int) + 1)
    (M2 : ∀ p q : Int, 1 ≤ p → p ≤ (n : Int) + 1 → 1 ≤ q → q ≤ (n : Int) + 1 →
      q - p < j - i → A (n + 1) d p q = 1) :
    Hlo (n + 1) d ≤ Hlo n d' := by
  have hb := Hlo_le_sub hd hN
  have hb' := (Hbars_bounds hd).1
  push_cast at hb'
  apply Hlo_ge hdel.mem' (by omega)
  intro hk
  exact TA hd hdel he M1 hj1 hj2 M2 (by omega) (by omega) (T_Hlo_nonneg hd (by push_cast; omega) (by push_cast; omega))

theorem HL_B {n : Nat} {d d' : List Bool} {i j j' : Int} (hd : d ∈ deals (n + 1))
    (hN : A (n + 1) d 1 (n + 1) = -1) (hdel : IsDel n d d' i j')
    (M1 : A (n + 1) d i j = -1) (hj1 : 1 ≤ j) (hj2 : j ≤ (n : Int) + 1)
    (M2 : ∀ p q : Int, 1 ≤ p → p ≤ (n : Int) + 1 → 1 ≤ q → q ≤ (n : Int) + 1 →
      q - p < j - i → A (n + 1) d p q = 1) :
    Hlo (n + 1) d - 1 ≤ Hlo n d' := by
  have hb := Hlo_le_sub hd hN
  have hb' := (Hbars_bounds hd).1
  push_cast at hb'
  apply Hlo_ge hdel.mem' (by omega)
  intro hk
  have := T_Hlo_nonneg hd (by push_cast; omega) (by push_cast; omega)
  exact TB hd hdel M1 hj1 hj2 M2 (by omega) (by omega) (by rw [Int.sub_add_cancel]; exact this)

theorem HL2 {n : Nat} {d d' : List Bool} {j : Int} (hd : d ∈ deals (n + 1))
    (hdel : IsDel n d d' 1 j) (hcol : A (n + 1) d (n + 1) j = -1) :
    Hlo (n + 1) d ≤ n - 1 ∧ Hlo (n + 1) d ≤ Hlo n d' ∧
      (Hlo (n + 1) d ≤ n - 2 → Hlo (n + 1) d + 1 ≤ Hlo n d') := by
  have hj1 := hdel.j1
  have hj2 := hdel.j2
  have hN : A (n + 1) d 1 (n + 1) = -1 := by
    rcases A_pm hd (i := 1) (j := (n + 1 : Nat)) le_rfl (by omega) (by push_cast; omega) le_rfl with h | h
    · have : A (n + 1) d (n + 1) j = 1 :=
        A_mono hd (i := 1) (j := (n + 1 : Nat)) (i' := (n + 1 : Nat)) (j' := j) le_rfl (by omega)
          le_rfl hj1 (by omega) le_rfl h
      push_cast at this
      omega
    · exact h
  have hb := Hlo_le_sub hd hN
  have hb' := (Hbars_bounds hd).1
  push_cast at hb'
  refine ⟨hb, ?_, fun h2 => ?_⟩
  · apply Hlo_ge hdel.mem' (by omega)
    intro hk
    have h1 := TC2 hd hdel hcol (k := Hlo (n + 1) d) (by omega) (by omega)
    have h2 := T_pos_of_lt_Hlo hd (k := Hlo (n + 1) d - 1) (by push_cast; omega) (by omega)
    omega
  · apply Hlo_ge hdel.mem' (by omega)
    intro hk
    have h1 := TC2 hd hdel hcol (k := Hlo (n + 1) d + 1) (by omega) (by omega)
    have h2 := T_Hlo_nonneg hd (by push_cast; omega) (by push_cast; omega)
    rw [Int.add_sub_cancel] at h1
    omega

theorem HL3 {n : Nat} {d d' : List Bool} {i j : Int} (hd : d ∈ deals (n + 1))
    (hN : A (n + 1) d 1 (n + 1) = -1) (hdel : IsDel n d d' i j) (hi : A (n + 1) d i j = 1)
    (hmin : ∀ p : Int, 1 ≤ p → p < i → A (n + 1) d p j = -1) :
    Hlo (n + 1) d - 1 ≤ Hlo n d' ∧
      (((n : Int) + 1 + Hlo (n + 1) d) % 2 = 1 → Hlo (n + 1) d ≤ Hlo n d') := by
  have hb := Hlo_le_sub hd hN
  have hb' := (Hbars_bounds hd).1
  push_cast at hb'
  refine ⟨?_, fun hpar => ?_⟩
  · apply Hlo_ge hdel.mem' (by omega)
    intro hk
    have h1 := TC3 hd hdel hi hmin (k := Hlo (n + 1) d - 1) (by omega) (by omega)
    have h2 := T_pos_of_lt_Hlo hd (k := Hlo (n + 1) d - 1) (by push_cast; omega) (by omega)
    omega
  · apply Hlo_ge hdel.mem' (by omega)
    intro hk
    have h1 := TC3 hd hdel hi hmin (k := Hlo (n + 1) d) (by omega) (by omega)
    have h2 := T_Hlo_nonneg hd (by push_cast; omega) (by push_cast; omega)
    have h3 := T_parity hd (k := Hlo (n + 1) d) (by push_cast; omega) (by push_cast; omega)
    push_cast at h3
    omega

/-! ## Choosing the cards -/

theorem exists_normal {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1))
    (hN : A (n + 1) d 1 (n + 1) = -1) :
    ∃ i j : Int, 1 ≤ i ∧ i ≤ (n : Int) + 1 ∧ 1 ≤ j ∧ j ≤ (n : Int) + 1 ∧ A (n + 1) d i j = -1 ∧
      ∀ p q : Int, 1 ≤ p → p ≤ (n : Int) + 1 → 1 ≤ q → q ≤ (n : Int) + 1 →
        q - p < j - i → A (n + 1) d p q = 1 := by
  classical
  have hex : ∃ s : Nat, ∃ i j : Int, 1 ≤ i ∧ i ≤ (n : Int) + 1 ∧ 1 ≤ j ∧ j ≤ (n : Int) + 1 ∧
      A (n + 1) d i j = -1 ∧ j - i + (n + 1) = s :=
    ⟨2 * n + 1, 1, n + 1, le_rfl, by omega, by omega, le_rfl, by push_cast at hN; exact hN, by omega⟩
  obtain ⟨i, j, hi1, hi2, hj1, hj2, hA, hs⟩ := Nat.find_spec hex
  refine ⟨i, j, hi1, hi2, hj1, hj2, hA, ?_⟩
  intro p q hp1 hp2 hq1 hq2 hlt
  rcases A_pm hd hp1 (by omega) hq1 (by omega) with h | h
  · exact h
  · exfalso
    have hmin := Nat.find_min hex (m := (q - p + (n + 1)).toNat) (by omega)
    exact hmin ⟨p, q, hp1, hp2, hq1, hq2, h, by omega⟩

theorem exists_first {n : Nat} {d : List Bool} {j : Int} (hd : d ∈ deals (n + 1))
    (hj1 : 1 ≤ j) (hj2 : j ≤ (n : Int) + 1) (hcol : A (n + 1) d (n + 1) j = 1) :
    ∃ i : Int, 1 ≤ i ∧ i ≤ (n : Int) + 1 ∧ A (n + 1) d i j = 1 ∧
      ∀ p : Int, 1 ≤ p → p < i → A (n + 1) d p j = -1 := by
  classical
  have hex : ∃ t : Nat, A (n + 1) d ((t : Int) + 1) j = 1 :=
    ⟨n, by push_cast at hcol ⊢; exact hcol⟩
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ n := Nat.find_min' hex (by push_cast at hcol ⊢; exact hcol)
  refine ⟨(Nat.find hex : Int) + 1, by omega, by omega, hspec, ?_⟩
  intro p hp1 hp
  rcases A_pm hd hp1 (by omega) hj1 hj2 with h | h
  · exfalso
    have hmin := Nat.find_min hex (m := (p - 1).toNat) (by omega)
    apply hmin
    have : ((p - 1).toNat : Int) + 1 = p := by omega
    rw [this]; exact h
  · exact h


end P82

open P82 in
theorem P82Lead {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1)) :
    LeadGe n d (F (n + 1) (Hlo (n + 1) d)) := by
  by_cases hN : A (n + 1) d 1 (n + 1) = 1
  · -- all West's cards are high
    refine ⟨1, le_rfl, by omega, fun j hj1 hj2 d' hdel => ?_⟩
    have hw : A (n + 1) d 1 j = 1 := A_mono hd le_rfl le_rfl (by omega) hj1 hj2 (by omega) hN
    have hlo : Hlo (n + 1) d = n + 1 := by
      have := (Hlo_eq_n_iff hd (by omega)).2 (by push_cast; exact hN)
      push_cast at this; exact this
    have h1 := HLall hN hdel
    have h2 := Hlo_le_H hdel.mem'
    unfold payD F
    simp only [hw, ↓reduceIte]
    rw [hlo]
    push_cast
    omega
  · have hN' : A (n + 1) d 1 (n + 1) = -1 := by
      rcases A_pm hd (i := 1) (j := (n + 1 : Nat)) le_rfl (by omega) (by omega) le_rfl with h | h
      · push_cast at h; exact absurd h hN
      · push_cast at h; exact h
    obtain ⟨i, j, hi1, hi2, hj1, hj2, M1, M2⟩ := exists_normal hd hN'
    refine ⟨i, hi1, hi2, fun j' hj'1 hj'2 d' hdel => ?_⟩
    have h2 := Hlo_le_H hdel.mem'
    by_cases hw : A (n + 1) d i j' = 1
    · have h1 := HL_B hd hN' hdel M1 hj1 hj2 M2
      unfold payD F
      simp only [hw, ↓reduceIte]
      omega
    · have he : A (n + 1) d i j' = -1 := by
        rcases A_pm hd hi1 hi2 hj'1 hj'2 with h | h
        · exact absurd h hw
        · exact h
      have h1 := HL_A hd hN' hdel he M1 hj1 hj2 M2
      unfold payD F
      simp only [hw, ↓reduceIte]
      omega

open P82 in
theorem P82Second {n : Nat} {d : List Bool} (hd : d ∈ deals (n + 1)) :
    SecondGe n d (G (n + 1) (Hlo (n + 1) d)) := by
  intro j hj1 hj2
  by_cases hcol : A (n + 1) d (n + 1) j = 1
  · by_cases hN : A (n + 1) d 1 (n + 1) = 1
    · -- all West's cards are high: any card wins
      refine ⟨1, le_rfl, by omega, fun d' hdel => ?_⟩
      have hw : A (n + 1) d 1 j = 1 := A_mono hd le_rfl le_rfl (by omega) hj1 hj2 (by omega) hN
      have hlo : Hlo (n + 1) d = n + 1 := by
        have := (Hlo_eq_n_iff hd (by omega)).2 (by push_cast; exact hN)
        push_cast at this; exact this
      have h1 := HLall hN hdel
      have h2 := Hlo_le_H hdel.mem'
      unfold payD G F
      simp only [hw, ↓reduceIte]
      rw [hlo]
      push_cast
      omega
    · have hN' : A (n + 1) d 1 (n + 1) = -1 := by
        rcases A_pm hd (i := 1) (j := (n + 1 : Nat)) le_rfl (by omega) (by omega) le_rfl with h | h
        · push_cast at h; exact absurd h hN
        · push_cast at h; exact h
      obtain ⟨i, hi1, hi2, hi, hmin⟩ := exists_first hd hj1 hj2 hcol
      refine ⟨i, hi1, hi2, fun d' hdel => ?_⟩
      obtain ⟨h1, h3⟩ := HL3 hd hN' hdel hi hmin
      have h2 := Hlo_le_H hdel.mem'
      unfold payD G F
      simp only [hi, ↓reduceIte]
      omega
  · have hcol' : A (n + 1) d (n + 1) j = -1 := by
      rcases A_pm hd (i := (n + 1 : Nat)) (j := j) (by omega) le_rfl hj1 hj2 with h | h
      · push_cast at h; exact absurd h hcol
      · push_cast at h; exact h
    refine ⟨1, le_rfl, by omega, fun d' hdel => ?_⟩
    have hw : ¬ A (n + 1) d 1 j = 1 := by
      intro h
      have : A (n + 1) d (n + 1) j = 1 :=
        A_mono hd (i := 1) (j := j) (i' := (n + 1 : Nat)) (j' := j) le_rfl (by omega) le_rfl hj1
          le_rfl (by omega) h
      push_cast at this
      omega
    obtain ⟨h1, h2, h3⟩ := HL2 hd hdel hcol'
    have h4 := Hlo_le_H hdel.mem'
    unfold payD G F
    simp only [hw, ↓reduceIte]
    omega

end W91
end Whist
