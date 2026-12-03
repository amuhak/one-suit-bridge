import Whist.W91.Main

/-!
# Wästlund §4, §5, §8: the normal strategy

Wästlund, "A solution of two-person single-suit Whist", Electron. J. Combin. 12 (2005), #R43.

A deal is `d : List Bool` (see `Whist.W91`); `A n d i j = 1` iff West's `i`-th lowest card beats
East's `j`-th lowest, and `sub d i j` is the deal left after those two cards are played.

* `NormalLead`/`IsNormalLead` (§4.2), `reply` (§4.1, West second), `eReply` (East second).
* `Vn ℓ n d` / `Vn' ℓ n d`: West's score (tricks won minus tricks lost) when West plays the normal
  strategy throughout (lead rule `ℓ`) and East plays optimally (minimises), West / East on lead.
  `VnE`, `VnE'`: the mirror image (East normal, West optimal), via `d.map not`.
* `normal_secures_Hlo`, `normal_tricks_west`, `normal_east_secures_Hhi`, `normal_tricks_east`:
  **Theorem 8.2** for the normal strategy itself (not just for the value `H`).
* `normal_four_games`: **Theorem 8.3**.
* `lemma51`, `lemma51_eq7`, `lemma51_entry`: **Lemma 5.1**. `prop41`: **Proposition 4.1**.
-/

namespace Whist
namespace Paper
namespace Normal

open W91

/-! ## The minimum over East's cards -/

/-- `minOn f lo c = min (f lo) (f (lo + 1)) … (f (lo + c))`. -/
def minOn (f : Int → Int) (lo : Int) : Nat → Int
  | 0 => f lo
  | c + 1 => min (f lo) (minOn f (lo + 1) c)

theorem le_minOn_iff {f : Int → Int} {x : Int} : ∀ {lo : Int} {c : Nat},
    x ≤ minOn f lo c ↔ ∀ j : Int, lo ≤ j → j ≤ lo + c → x ≤ f j
  | lo, 0 => by
    simp only [minOn]
    constructor
    · intro h j h1 h2; have : j = lo := by push_cast at h2; omega
      subst this; exact h
    · intro h; exact h lo le_rfl (by push_cast; omega)
  | lo, c + 1 => by
    simp only [minOn, le_min_iff]
    rw [le_minOn_iff]
    constructor
    · rintro ⟨h1, h2⟩ j hj1 hj2
      by_cases hj : j = lo
      · subst hj; exact h1
      · exact h2 j (by omega) (by push_cast at hj2 ⊢; omega)
    · intro h
      exact ⟨h lo le_rfl (by push_cast; omega), fun j hj1 hj2 =>
        h j (by omega) (by push_cast at hj2 ⊢; omega)⟩

theorem exists_minOn (f : Int → Int) : ∀ (lo : Int) (c : Nat),
    ∃ j : Int, lo ≤ j ∧ j ≤ lo + c ∧ minOn f lo c = f j
  | lo, 0 => ⟨lo, le_rfl, by push_cast; omega, rfl⟩
  | lo, c + 1 => by
    obtain ⟨j, h1, h2, h3⟩ := exists_minOn f (lo + 1) c
    simp only [minOn]
    by_cases h : f lo ≤ minOn f (lo + 1) c
    · exact ⟨lo, le_rfl, by push_cast; omega, by rw [min_eq_left h]⟩
    · exact ⟨j, by omega, by push_cast at h2 ⊢; omega, by rw [min_eq_right (by omega), h3]⟩

/-! ## The normal strategy -/

/-- **Normal lead** (§4.2). `i` is a normal lead for West in `d` (size `n + 1`): if all West's cards
are higher than all East's (`A 1 (n+1) = 1`) any lead will do; otherwise choose `i` and `j` with
`A i j = -1` and `j - i` as small as possible, and lead `W_i`. -/
def NormalLead (n : Nat) (d : List Bool) (i : Int) : Prop :=
  1 ≤ i ∧ i ≤ n + 1 ∧
  (A (n + 1) d 1 (n + 1) = 1 ∨
    (A (n + 1) d 1 (n + 1) = -1 ∧ ∃ j : Int, 1 ≤ j ∧ j ≤ n + 1 ∧ A (n + 1) d i j = -1 ∧
      ∀ p q : Int, 1 ≤ p → p ≤ n + 1 → 1 ≤ q → q ≤ n + 1 → A (n + 1) d p q = -1 →
        j - i ≤ q - p))

/-- A lead rule `ℓ` (`ℓ n d` is the card index West leads in a deal `d` of size `n + 1`) is
normal if it always chooses a normal lead. The theorems below hold for every such rule
(the paper leaves ties open); `exists_normalLead` shows there is one. -/
def IsNormalLead (ℓ : Nat → List Bool → Int) : Prop :=
  ∀ (n : Nat) (d : List Bool), d ∈ deals (n + 1) → NormalLead n d (ℓ n d)

open Classical in
/-- **Normal reply** (§4.1) to East's lead of his `j`-th card in `d` (size `n + 1`): the cheapest
winning card of West (index `t + 1` least with `A (t+1) j = 1`), and the lowest card (index `1`)
if no card wins. -/
noncomputable def reply (n : Nat) (d : List Bool) (j : Int) : Int :=
  if h : ∃ t : Nat, A (n + 1) d ((t : Int) + 1) j = 1 then (Nat.find h : Int) + 1 else 1

mutual
/-- `Vn ℓ n d`: West's score in `d` (size `n`), West on lead, when West plays the normal strategy
(lead rule `ℓ`, normal replies) throughout and East plays optimally. The trick winner leads the
next trick. -/
noncomputable def Vn (ℓ : Nat → List Bool → Int) : Nat → List Bool → Int
  | 0, _ => 0
  | n + 1, d => minOn (fun j =>
      if A (n + 1) d (ℓ n d) j = 1 then 1 + Vn ℓ n (sub d (ℓ n d) j)
      else -1 + Vn' ℓ n (sub d (ℓ n d) j)) 1 n

/-- `Vn' ℓ n d`: as `Vn`, but with East on lead. -/
noncomputable def Vn' (ℓ : Nat → List Bool → Int) : Nat → List Bool → Int
  | 0, _ => 0
  | n + 1, d => minOn (fun j =>
      if A (n + 1) d (reply n d j) j = 1 then 1 + Vn ℓ n (sub d (reply n d j) j)
      else -1 + Vn' ℓ n (sub d (reply n d j) j)) 1 n
end

theorem Vn_succ (ℓ : Nat → List Bool → Int) (n : Nat) (d : List Bool) :
    Vn ℓ (n + 1) d = minOn (fun j =>
      if A (n + 1) d (ℓ n d) j = 1 then 1 + Vn ℓ n (sub d (ℓ n d) j)
      else -1 + Vn' ℓ n (sub d (ℓ n d) j)) 1 n := by
  rw [Vn]

theorem Vn'_succ (ℓ : Nat → List Bool → Int) (n : Nat) (d : List Bool) :
    Vn' ℓ (n + 1) d = minOn (fun j =>
      if A (n + 1) d (reply n d j) j = 1 then 1 + Vn ℓ n (sub d (reply n d j) j)
      else -1 + Vn' ℓ n (sub d (reply n d j) j)) 1 n := by
  rw [Vn']


variable {n : Nat} {d : List Bool}

/-! ## Specification of the normal reply and existence of a normal lead -/

theorem reply_spec (hd : d ∈ deals (n + 1)) {j : Int} (hj1 : 1 ≤ j) (hj2 : j ≤ (n : Int) + 1) :
    1 ≤ reply n d j ∧ reply n d j ≤ n + 1 ∧
    (A (n + 1) d (n + 1) j = 1 → A (n + 1) d (reply n d j) j = 1 ∧
      ∀ p : Int, 1 ≤ p → p < reply n d j → A (n + 1) d p j = -1) ∧
    (A (n + 1) d (n + 1) j = -1 → reply n d j = 1) := by
  classical
  by_cases hcol : A (n + 1) d (n + 1) j = 1
  · have hex : ∃ t : Nat, A (n + 1) d ((t : Int) + 1) j = 1 :=
      ⟨n, by exact hcol⟩
    have hspec := Nat.find_spec hex
    have hle : Nat.find hex ≤ n := Nat.find_min' hex (by exact hcol)
    have hr : reply n d j = (Nat.find hex : Int) + 1 := by unfold reply; simp only [hex, ↓reduceDIte]
    rw [hr]
    refine ⟨by omega, by omega, fun _ => ⟨hspec, ?_⟩, fun h => by omega⟩
    intro p hp1 hp
    rcases A_pm hd hp1 (by omega) hj1 hj2 with h | h
    · exfalso
      have hmin := Nat.find_min hex (m := (p - 1).toNat) (by omega)
      apply hmin
      have : ((p - 1).toNat : Int) + 1 = p := by omega
      rw [this]; exact h
    · exact h
  · have hcol' : A (n + 1) d (n + 1) j = -1 := by
      rcases A_pm hd (i := (n + 1 : Nat)) (j := j) (by omega) le_rfl hj1 hj2 with h | h
      · push_cast at h; exact absurd h hcol
      · push_cast at h; exact h
    have hne : ¬ ∃ t : Nat, A (n + 1) d ((t : Int) + 1) j = 1 := by
      rintro ⟨t, ht⟩
      by_cases htn : t ≤ n
      · have := A_mono hd (i := (t : Int) + 1) (j := j) (i' := ((n + 1 : Nat) : Int)) (j' := j)
          (by omega) (by push_cast; omega) le_rfl hj1 le_rfl hj2 ht
        push_cast at this; omega
      · rw [A_out (by omega)] at ht; omega
    have hr : reply n d j = 1 := by unfold reply; simp only [hne, ↓reduceDIte]
    rw [hr]
    exact ⟨le_rfl, by omega, fun h => absurd h hcol, fun _ => rfl⟩

theorem exists_normalLead : ∃ ℓ : Nat → List Bool → Int, IsNormalLead ℓ := by
  classical
  have key : ∀ (n : Nat) (d : List Bool), ∃ i : Int, d ∈ deals (n + 1) → NormalLead n d i := by
    intro n d
    by_cases hd : d ∈ deals (n + 1)
    · by_cases hN : A (n + 1) d 1 (n + 1) = 1
      · exact ⟨1, fun _ => ⟨le_rfl, by omega, Or.inl hN⟩⟩
      · have hN' : A (n + 1) d 1 (n + 1) = -1 := by
          rcases A_pm hd (i := 1) (j := (n + 1 : Nat)) le_rfl (by omega) (by omega) le_rfl
            with h | h
          · push_cast at h; exact absurd h hN
          · push_cast at h; exact h
        obtain ⟨i, j, hi1, hi2, hj1, hj2, hA, hmin⟩ := P82.exists_normal hd hN'
        refine ⟨i, fun _ => ⟨hi1, hi2, Or.inr ⟨hN', j, hj1, hj2, hA, ?_⟩⟩⟩
        intro p q hp1 hp2 hq1 hq2 hpq
        by_contra hlt
        have := hmin p q hp1 hp2 hq1 hq2 (by omega)
        omega
    · exact ⟨1, fun h => absurd h hd⟩
  choose ℓ hℓ using key
  exact ⟨ℓ, fun n d hd => hℓ n d hd⟩

/-! ## One step of Theorem 8.2 -/

open P82 in
/-- West leads a normal card; East answers with `j`. -/
theorem step_lead (hd : d ∈ deals (n + 1)) {i : Int} (hi : NormalLead n d i) {j : Int}
    (hj1 : 1 ≤ j) (hj2 : j ≤ (n : Int) + 1) {d' : List Bool} (hdel : IsDel n d d' i j) :
    F (n + 1) (Hlo (n + 1) d) ≤
      if A (n + 1) d i j = 1 then 1 + F n (Hlo n d') else -1 + G n (Hlo n d') := by
  obtain ⟨hi1, hi2, hcase⟩ := hi
  rcases hcase with hN | ⟨hN', j0, hj01, hj02, M1, hminl⟩
  · have hw : A (n + 1) d i j = 1 := A_mono hd le_rfl hi1 hi2 hj1 hj2 (by omega) hN
    have hlo : Hlo (n + 1) d = n + 1 := by
      have := (Hlo_eq_n_iff hd (by omega)).2 (by push_cast; exact hN)
      push_cast at this; exact this
    have h1 := HLall hN hdel
    simp only [hw, ↓reduceIte]
    rw [hlo, h1]
    unfold F
    push_cast
    omega
  · have M2 : ∀ p q : Int, 1 ≤ p → p ≤ (n : Int) + 1 → 1 ≤ q → q ≤ (n : Int) + 1 →
        q - p < j0 - i → A (n + 1) d p q = 1 := by
      intro p q hp1 hp2 hq1 hq2 hlt
      rcases A_pm hd hp1 (by omega) hq1 (by omega) with h | h
      · exact h
      · have := hminl p q hp1 hp2 hq1 hq2 h
        omega
    by_cases hw : A (n + 1) d i j = 1
    · have h1 := HL_B hd hN' hdel M1 hj01 hj02 M2
      simp only [hw, ↓reduceIte]
      unfold F
      omega
    · have he : A (n + 1) d i j = -1 := by
        rcases A_pm hd hi1 hi2 hj1 hj2 with h | h
        · exact absurd h hw
        · exact h
      have h1 := HL_A hd hN' hdel he M1 hj01 hj02 M2
      simp only [hw, ↓reduceIte]
      unfold G F
      omega

open P82 in
/-- East leads his `j`-th card; West answers with `i`, the normal reply. -/
theorem step_second (hd : d ∈ deals (n + 1)) {i j : Int} (hj1 : 1 ≤ j) (hj2 : j ≤ (n : Int) + 1)
    (hr : (A (n + 1) d (n + 1) j = 1 → A (n + 1) d i j = 1 ∧
      ∀ p : Int, 1 ≤ p → p < i → A (n + 1) d p j = -1) ∧ (A (n + 1) d (n + 1) j = -1 → i = 1))
    {d' : List Bool} (hdel : IsDel n d d' i j) :
    G (n + 1) (Hlo (n + 1) d) ≤
      if A (n + 1) d i j = 1 then 1 + F n (Hlo n d') else -1 + G n (Hlo n d') := by
  by_cases hcol : A (n + 1) d (n + 1) j = 1
  · obtain ⟨hw, hmin⟩ := hr.1 hcol
    by_cases hN : A (n + 1) d 1 (n + 1) = 1
    · have hlo : Hlo (n + 1) d = n + 1 := by
        have := (Hlo_eq_n_iff hd (by omega)).2 (by push_cast; exact hN)
        push_cast at this; exact this
      have h1 := HLall hN hdel
      simp only [hw, ↓reduceIte]
      rw [hlo, h1]
      unfold G F
      push_cast
      omega
    · have hN' : A (n + 1) d 1 (n + 1) = -1 := by
        rcases A_pm hd (i := 1) (j := (n + 1 : Nat)) le_rfl (by omega) (by omega) le_rfl
          with h | h
        · push_cast at h; exact absurd h hN
        · push_cast at h; exact h
      obtain ⟨h1, h3⟩ := HL3 hd hN' hdel hw hmin
      simp only [hw, ↓reduceIte]
      unfold G F
      omega
  · have hcol' : A (n + 1) d (n + 1) j = -1 := by
      rcases A_pm hd (i := (n + 1 : Nat)) (j := j) (by omega) le_rfl hj1 hj2 with h | h
      · push_cast at h; exact absurd h hcol
      · push_cast at h; exact h
    have hi1 := hr.2 hcol'
    subst hi1
    have hw : ¬ A (n + 1) d 1 j = 1 := by
      intro h
      have : A (n + 1) d (n + 1) j = 1 :=
        A_mono hd (i := 1) (j := j) (i' := (n + 1 : Nat)) (j' := j) le_rfl (by omega) le_rfl hj1
          le_rfl (by omega) h
      omega
    obtain ⟨h1, h2, h3⟩ := HL2 hd hdel hcol'
    simp only [hw, ↓reduceIte]
    unfold G F
    omega

/-! ## Theorem 8.2 -/

theorem normal_ge_aux {ℓ : Nat → List Bool → Int} (hℓ : IsNormalLead ℓ) :
    ∀ (n : Nat) (d : List Bool), d ∈ deals n →
      F n (Hlo n d) ≤ Vn ℓ n d ∧ G n (Hlo n d) ≤ Vn' ℓ n d
  | 0, d, hd => by
    have hb := (Hbars_bounds hd).1
    have h0 : Hlo 0 d = 0 := by
      push_cast at hb; have := (Hbars_bounds hd).2.1; push_cast at this; omega
    rw [h0]
    simp [Vn, Vn', F, G]
  | n + 1, d, hd => by
    have ih := normal_ge_aux hℓ n
    constructor
    · rw [Vn_succ, le_minOn_iff]
      intro j hj1 hj2
      have hj2' : j ≤ (n : Int) + 1 := by omega
      have hdel := isDel_sub hd (hℓ n d hd).1 (hℓ n d hd).2.1 hj1 hj2'
      have h1 := step_lead hd (hℓ n d hd) hj1 hj2' hdel
      have h2 := ih _ hdel.mem'
      show _ ≤ (if A (n + 1) d (ℓ n d) j = 1 then 1 + Vn ℓ n (sub d (ℓ n d) j)
        else -1 + Vn' ℓ n (sub d (ℓ n d) j))
      split_ifs at h1 ⊢ <;> omega
    · rw [Vn'_succ, le_minOn_iff]
      intro j hj1 hj2
      have hj2' : j ≤ (n : Int) + 1 := by omega
      obtain ⟨r1, r2, r3, r4⟩ := reply_spec hd hj1 hj2'
      have hdel := isDel_sub hd r1 r2 hj1 hj2'
      have h1 := step_second hd hj1 hj2' ⟨r3, r4⟩ hdel
      have h2 := ih _ hdel.mem'
      show _ ≤ (if A (n + 1) d (reply n d j) j = 1 then 1 + Vn ℓ n (sub d (reply n d j) j)
        else -1 + Vn' ℓ n (sub d (reply n d j) j))
      split_ifs at h1 ⊢ <;> omega

/-! ## Parity: tricks are whole numbers -/

theorem Vn_parity (ℓ : Nat → List Bool → Int) :
    ∀ (n : Nat) (d : List Bool), ((n : Int) + Vn ℓ n d) % 2 = 0 ∧ ((n : Int) + Vn' ℓ n d) % 2 = 0
  | 0, d => by simp [Vn, Vn']
  | n + 1, d => by
    have ih := fun d' => Vn_parity ℓ n d'
    constructor
    · rw [Vn_succ]
      obtain ⟨j, -, -, hj⟩ := exists_minOn (fun j =>
        if A (n + 1) d (ℓ n d) j = 1 then 1 + Vn ℓ n (sub d (ℓ n d) j)
        else -1 + Vn' ℓ n (sub d (ℓ n d) j)) 1 n
      rw [hj]
      have h1 := ih (sub d (ℓ n d) j)
      split_ifs <;> push_cast <;> omega
    · rw [Vn'_succ]
      obtain ⟨j, -, -, hj⟩ := exists_minOn (fun j =>
        if A (n + 1) d (reply n d j) j = 1 then 1 + Vn ℓ n (sub d (reply n d j) j)
        else -1 + Vn' ℓ n (sub d (reply n d j) j)) 1 n
      rw [hj]
      have h1 := ih (sub d (reply n d j) j)
      split_ifs <;> push_cast <;> omega

/-! ## Symmetry: East's normal strategy

East plays the normal strategy in `d` exactly when "West" does in the deal with the hands
exchanged, `d.map not`. -/

/-- West's score in `d` (size `n`), West on lead, when **East** plays the normal strategy
throughout and West plays optimally (to maximise). -/
noncomputable def VnE (ℓ : Nat → List Bool → Int) (n : Nat) (d : List Bool) : Int :=
  -Vn' ℓ n (d.map not)

/-- West's score in `d`, East on lead, East playing the normal strategy and West optimally. -/
noncomputable def VnE' (ℓ : Nat → List Bool → Int) (n : Nat) (d : List Bool) : Int :=
  -Vn ℓ n (d.map not)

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

/-- `H̲` of the swapped deal: `H̲(d.map not) ≥ −H̄(d)` (in fact equality; cf. `Whist.W91.Symm`). -/
theorem Hlo_map_not_ge (hd : d ∈ deals n) : -Hhi n d ≤ Hlo n (d.map not) := by
  have hd' := map_not_mem_deals hd
  have hb := Hbars_bounds hd
  have hb' := Hbars_bounds hd'
  have hle := Hlo_le_Hhi hd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hb hb'; omega
  have hn' : 1 ≤ n := hn
  have x1 := Hhi_eq_neg_n_iff hd hn'
  have x2 := Hlo_eq_n_iff hd hn'
  have y1 := Hlo_eq_n_iff hd' hn'
  have p1 := A_pm hd (i := n) (j := 1) (by omega) le_rfl le_rfl (by omega)
  have a2 := A_map_not hd 1 n
  by_cases h1 : Hhi n d = -n
  · have : Hlo n (d.map not) = n := y1.2 (by have := x1.1 h1; omega)
    omega
  · by_cases h2 : Hhi n d = n
    · omega
    · have hT := T_Hhi_nonpos hd (by omega) (by omega)
      exact le_Hlo_of_T_nonneg hd' (k := -Hhi n d) (by omega) (by omega)
        (by rw [T_map_not hd, neg_neg]; omega)

/-! ## Theorem 8.2 and 8.3 -/

/-- Number of tricks won by a player whose score (tricks won minus tricks lost) is `s`
in a deal of size `n`. -/
def tricks (n : Nat) (s : Int) : Int := (n + s) / 2

/-- **Theorem 8.2** (Wästlund, p. 13), score form, West's half. Using the normal strategy, West
(who has `n` tricks to play) takes at least `⌊(n + H̲)/2⌋` tricks if he is on lead and
`⌈(n + H̲)/2⌉` if East is on lead, whatever East does. In terms of scores
(`F n h = 2⌊(n + h)/2⌋ − n`, `G n h = 2⌈(n + h)/2⌉ − n`):
`F n H̲ ≤ Vn n d` and `G n H̲ ≤ Vn' n d`, for every deal and every normal lead rule. -/
theorem normal_secures_Hlo {ℓ : Nat → List Bool → Int} (hℓ : IsNormalLead ℓ) (hd : d ∈ deals n) :
    F n (Hlo n d) ≤ Vn ℓ n d ∧ G n (Hlo n d) ≤ Vn' ℓ n d :=
  normal_ge_aux hℓ n d hd

/-- **Theorem 8.2** (p. 13), West's half in tricks: West takes at least `⌊(n + H̲)/2⌋` tricks on
lead and `⌈(n + H̲)/2⌉` when East is on lead. -/
theorem normal_tricks_west {ℓ : Nat → List Bool → Int} (hℓ : IsNormalLead ℓ) (hd : d ∈ deals n) :
    ((n : Int) + Hlo n d) / 2 ≤ tricks n (Vn ℓ n d) ∧
    ((n : Int) + Hlo n d + 1) / 2 ≤ tricks n (Vn' ℓ n d) := by
  obtain ⟨h1, h2⟩ := normal_secures_Hlo hℓ hd
  unfold F at h1
  unfold G F at h2
  unfold tricks
  omega

/-- **Theorem 8.2** (p. 13), East's half, score form: if East plays the normal strategy, West's
score is at most `F n H̄` with West on lead and at most `G n H̄` with East on lead (East takes at
least `⌈(n − H̄)/2⌉`, resp. `⌊(n − H̄)/2⌋`, tricks). -/
theorem normal_east_secures_Hhi {ℓ : Nat → List Bool → Int} (hℓ : IsNormalLead ℓ)
    (hd : d ∈ deals n) :
    VnE ℓ n d ≤ F n (Hhi n d) ∧ VnE' ℓ n d ≤ G n (Hhi n d) := by
  obtain ⟨h1, h2⟩ := normal_secures_Hlo hℓ (map_not_mem_deals hd)
  have hs := Hlo_map_not_ge hd
  unfold VnE VnE'
  unfold F at h1 ⊢
  unfold G F at h2 ⊢
  omega

/-- **Theorem 8.2** (p. 13), East's half in tricks: East, playing the normal strategy, takes at
least `⌈(n − H̄)/2⌉` tricks when West is on lead and `⌊(n − H̄)/2⌋` when he himself is on lead. -/
theorem normal_tricks_east {ℓ : Nat → List Bool → Int} (hℓ : IsNormalLead ℓ) (hd : d ∈ deals n) :
    ((n : Int) - Hhi n d + 1) / 2 ≤ tricks n (-VnE ℓ n d) ∧
    ((n : Int) - Hhi n d) / 2 ≤ tricks n (-VnE' ℓ n d) := by
  obtain ⟨h1, h2⟩ := normal_east_secures_Hhi hℓ hd
  unfold F at h1
  unfold G F at h2
  unfold tricks
  omega

/-- **Theorem 8.3** (Wästlund, p. 16). Play a deal four times: with the West hand leading, with
the West hand second, with the East hand leading, with the East hand second, always with the
normal strategy. In the two games where we lead the normal strategy scores at least `n − 1`
tricks in total, in the two games where we play second at least `n`, hence at least `2n − 1`
in all four (against exactly `2n` with optimal play). -/
theorem normal_four_games {ℓ : Nat → List Bool → Int} (hℓ : IsNormalLead ℓ) (hd : d ∈ deals n) :
    (n : Int) - 1 ≤ tricks n (Vn ℓ n d) + tricks n (-VnE' ℓ n d) ∧
    (n : Int) ≤ tricks n (Vn' ℓ n d) + tricks n (-VnE ℓ n d) ∧
    2 * (n : Int) - 1 ≤ tricks n (Vn ℓ n d) + tricks n (Vn' ℓ n d) +
      tricks n (-VnE' ℓ n d) + tricks n (-VnE ℓ n d) := by
  obtain ⟨a1, a2⟩ := normal_tricks_west hℓ hd
  obtain ⟨b1, b2⟩ := normal_tricks_east hℓ hd
  have hle := (Hlo_le_Hhi hd).2
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## Lemma 5.1: the matrix after a trick between adjacent cards -/

private theorem getD_lt_getD {l : List Nat} (hl : l.Pairwise (· < ·)) {i j : Nat} (hij : i < j)
    (hj : j < l.length) : l.getD i 0 < l.getD j 0 := by
  rw [← List.getElem_eq_getD (h := by omega), ← List.getElem_eq_getD (h := hj)]
  exact List.pairwise_iff_getElem.1 hl i j (by omega) hj hij

theorem wCard_lt (hd : d ∈ deals n) {i j : Int} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    wCard d i < wCard d j := by
  have hl := length_leaderHand hd
  unfold leaderHand at hl
  exact getD_lt_getD (cardsOf_pairwise true 1 d) (by omega) (by omega)

theorem eCard_lt (hd : d ∈ deals n) {i j : Int} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    eCard d i < eCard d j := by
  have hl := length_followerHand hd
  unfold followerHand at hl
  exact getD_lt_getD (cardsOf_pairwise false 1 d) (by omega) (by omega)

/-- `W_i` and `E_j` are adjacent cards: `E_j = W_i + 1` or `E_j = W_i − 1` (Lemma 5.1). By the
choice of `i` and `j` (the leader's card highest in its sequence, the other player taking as
cheaply as possible) this always holds. -/
def Adjacent (d : List Bool) (i j : Int) : Prop :=
  wCard d i + 1 = eCard d j ∨ eCard d j + 1 = wCard d i

/-- Adjacent cards: `A p q = 1` for `p ≥ i`, `q ≤ j` and `A p q = -1` for `p ≤ i`, `q ≥ j`, except
at `(i, j)` itself. -/
theorem adjacent_facts (hd : d ∈ deals n) {i j : Int} (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hj1 : 1 ≤ j)
    (hj2 : j ≤ n) (hadj : Adjacent d i j) :
    (∀ p q : Int, 1 ≤ p → p ≤ n → 1 ≤ q → q ≤ n → i ≤ p → q ≤ j → (p ≠ i ∨ q ≠ j) →
      A n d p q = 1) ∧
    (∀ p q : Int, 1 ≤ p → p ≤ n → 1 ≤ q → q ≤ n → p ≤ i → j ≤ q → (p ≠ i ∨ q ≠ j) →
      A n d p q = -1) := by
  constructor
  · intro p q hp1 hp2 hq1 hq2 hpi hqj hne
    have h1 := wCard_le hd hi1 hpi hp2
    have h2 := eCard_le hd hq1 hqj hj2
    have h3 := wCard_ne_eCard hd hp1 hp2 hq1 hq2
    apply A_eq_one hp1 hp2 hq1 hq2
    rcases hne with hne | hne
    · have := wCard_lt hd hi1 (lt_of_le_of_ne hpi (Ne.symm hne)) hp2
      unfold Adjacent at hadj; omega
    · have := eCard_lt hd hq1 (lt_of_le_of_ne hqj hne) hj2
      unfold Adjacent at hadj; omega
  · intro p q hp1 hp2 hq1 hq2 hpi hqj hne
    have h1 := wCard_le hd hp1 hpi hi2
    have h2 := eCard_le hd hj1 hqj hq2
    have h3 := wCard_ne_eCard hd hp1 hp2 hq1 hq2
    apply A_eq_neg_one hp1 hp2 hq1 hq2
    rcases hne with hne | hne
    · have := wCard_lt hd hp1 (lt_of_le_of_ne hpi hne) hi2
      unfold Adjacent at hadj; omega
    · have := eCard_lt hd hj1 (lt_of_le_of_ne hqj (Ne.symm hne)) hq2
      unfold Adjacent at hadj; omega

/-- **Lemma 5.1, equations (7) and (9)** (Wästlund, p. 7). If the trick is played with the adjacent
cards `W_i`, `E_j`, the matrix `A'` of the remaining deal is `A` with row `i` and column `j`
removed and `A'(p, q) = A(p, q)` if `p < i` (or `q < j`), `A(p + 1, q + 1)` if `p ≥ i` (or
`q ≥ j`). -/
theorem lemma51_entry (hd : d ∈ deals (n + 1)) {d' : List Bool} {i j : Int}
    (hdel : IsDel n d d' i j) (hadj : Adjacent d i j) {p q : Int} (hp1 : 1 ≤ p) (hp2 : p ≤ n)
    (hq1 : 1 ≤ q) (hq2 : q ≤ n) :
    (p < i ∨ q < j → A n d' p q = A (n + 1) d p q) ∧
    (i ≤ p ∨ j ≤ q → A n d' p q = A (n + 1) d (p + 1) (q + 1)) := by
  obtain ⟨hP, hN⟩ := adjacent_facts hd hdel.i1 hdel.i2 hdel.j1 hdel.j2 hadj
  have e := hdel.entry p q hp1 hp2 hq1 hq2
  rw [e]
  have hi2 := hdel.i2
  have hj2 := hdel.j2
  by_cases hpi : p < i <;> by_cases hqj : q < j
  · simp [hpi, hqj]
  · simp only [hpi, hqj, ite_true, ite_false]
    have a1 := hN p q hp1 (by omega) hq1 (by omega) (by omega) (by omega) (Or.inl (by omega))
    have a2 := hN p (q + 1) hp1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega))
    have a3 := hN (p + 1) (q + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (Or.inr (by omega))
    refine ⟨fun _ => by omega, fun _ => by omega⟩
  · simp only [hpi, hqj, ite_true, ite_false]
    have a1 := hP p q hp1 (by omega) hq1 (by omega) (by omega) (by omega) (Or.inr (by omega))
    have a2 := hP (p + 1) q (by omega) (by omega) hq1 (by omega) (by omega) (by omega)
      (Or.inl (by omega))
    have a3 := hP (p + 1) (q + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (Or.inl (by omega))
    refine ⟨fun _ => by omega, fun _ => by omega⟩
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    simp [hpi, hqj]

/-- Equation (7). -/
theorem lemma51_eq7 (hd : d ∈ deals (n + 1)) {d' : List Bool} {i j : Int}
    (hdel : IsDel n d d' i j) (hadj : Adjacent d i j) {p q : Int} (hp1 : 1 ≤ p) (hp2 : p ≤ n)
    (hq1 : 1 ≤ q) (hq2 : q ≤ n) :
    A n d' p q = if p < i then A (n + 1) d p q else A (n + 1) d (p + 1) (q + 1) := by
  obtain ⟨h1, h2⟩ := lemma51_entry hd hdel hadj hp1 hp2 hq1 hq2
  by_cases h : p < i
  · simp only [h, ↓reduceIte]; exact h1 (Or.inl h)
  · simp only [h, ↓reduceIte]; exact h2 (Or.inl (by omega))

theorem sumFrom_sub_fun (f g : Int → Int) : ∀ (lo : Int) (c : Nat),
    sumFrom (fun p => f p - g p) lo c = sumFrom f lo c - sumFrom g lo c
  | _, 0 => by simp [sumFrom]
  | lo, c + 1 => by
    simp only [sumFrom]
    rw [sumFrom_sub_fun f g (lo + 1) c]; ring

theorem sumFrom_pt (p0 v : Int) : ∀ (lo : Int) (c : Nat),
    sumFrom (fun p => if p = p0 then v else 0) lo c = if lo ≤ p0 ∧ p0 < lo + c then v else 0
  | _, 0 => by simp [sumFrom]
  | lo, c + 1 => by
    simp only [sumFrom]
    rw [sumFrom_pt p0 v (lo + 1) c]
    push_cast
    by_cases h : lo = p0
    · subst h; simp
    · simp only [h, ite_false, zero_add]
      split_ifs <;> omega

open P82 in
/-- The diagonal sum after the trick: `T'_k = T_k − A_{i,i+k}` up to the two boundary entries
`A_{n+1-k, n+1}` and `A_{1-k, 1}` that do not occur in `A'`. -/
theorem lemma51_T_removed (hd : d ∈ deals (n + 1)) {d' : List Bool} {i j : Int}
    (hdel : IsDel n d d' i j) (hadj : Adjacent d i j) {k : Int} (hk1 : -(n : Int) ≤ k)
    (hk2 : k ≤ n) :
    T n d' k = T (n + 1) d k - A (n + 1) d i (i + k)
      - (if 1 ≤ (n : Int) + 1 - k ∧ (n : Int) + 1 - k < i then A (n + 1) d ((n : Int) + 1 - k) (n + 1)
          else 0)
      - (if i ≤ -k ∧ -k ≤ n then A (n + 1) d (1 - k) 1 else 0) := by
  have hi1 := hdel.i1
  have hi2 := hdel.i2
  have hj1 := hdel.j1
  have hj2 := hdel.j2
  set h : Int → Int := fun p => A (n + 1) d p (p + k) with hh
  set c1 : Int := (if (n : Int) + 1 - k < i then A (n + 1) d ((n : Int) + 1 - k) (n + 1) else 0)
    with hc1
  set c2 : Int := (if i ≤ -k then A (n + 1) d (-k + 1) 1 else 0) with hc2
  set e : Int → Int := fun p =>
    (if p = (n : Int) + 1 - k then c1 else 0) + (if p = -k then c2 else 0) with he
  have hpt : ∀ p : Int, 1 ≤ p → p ≤ n →
      A n d' p (p + k) = h (if p < i then p else p + 1) - e p := by
    intro p hp1 hp2
    simp only [hh, he]
    by_cases hq : 1 ≤ p + k ∧ p + k ≤ n
    · have h7 := lemma51_eq7 hd hdel hadj hp1 hp2 hq.1 hq.2
      rw [h7]
      have n1 : p ≠ (n : Int) + 1 - k := by omega
      have n2 : p ≠ -k := by omega
      simp only [n1, n2, ite_false, add_zero, sub_zero]
      by_cases hpi : p < i
      · simp [hpi]
      · simp [hpi]; rw [show p + 1 + k = p + k + 1 by ring]
    · rw [A_out (by omega)]
      by_cases hpi : p < i
      · have z : (if p = -k then c2 else 0) = 0 := by
          split_ifs with hc
          · rw [hc2]; simp only [show ¬ i ≤ -k by omega, ite_false]
          · rfl
        simp only [hpi, ite_true, z, add_zero]
        by_cases hc : p = (n : Int) + 1 - k
        · simp only [hc, ite_true, hc1, show (n : Int) + 1 - k < i by omega]
          rw [show (n : Int) + 1 - k + k = n + 1 by ring]; simp
        · simp only [hc, ite_false, sub_zero]
          exact (A_out (by omega)).symm
      · have z : (if p = (n : Int) + 1 - k then c1 else 0) = 0 := by
          split_ifs with hc
          · rw [hc1]; simp only [show ¬ (n : Int) + 1 - k < i by omega, ite_false]
          · rfl
        simp only [hpi, ite_false, z, zero_add]
        by_cases hc : p = -k
        · simp only [hc, ite_true, hc2, show i ≤ -k by omega]
          rw [show -k + 1 + k = 1 by ring]; simp
        · simp only [hc, ite_false, sub_zero]
          exact (A_out (by omega)).symm
  have hT' : T n d' k = sumFrom (fun p => h (if p < i then p else p + 1) - e p) 1 n := by
    unfold T isum
    rw [show ((n : Int) + 1 - 1).toNat = n by omega]
    exact sumFrom_congr (fun p h1 h2 => hpt p h1 (by omega))
  have hT : T (n + 1) d k = sumFrom h 1 (n + 1) := by
    unfold T isum
    rw [show (((n + 1 : Nat) : Int) + 1 - 1).toNat = n + 1 by omega]
  rw [hT', sumFrom_sub_fun, sumFrom_del h hi1 hi2, hT]
  have hE : sumFrom e 1 n =
      (if 1 ≤ (n : Int) + 1 - k ∧ (n : Int) + 1 - k < i then A (n + 1) d ((n : Int) + 1 - k) (n + 1)
        else 0) + (if i ≤ -k ∧ -k ≤ n then A (n + 1) d (1 - k) 1 else 0) := by
    simp only [he]
    rw [sumFrom_add_fun (fun p => if p = (n : Int) + 1 - k then c1 else 0)
      (fun p => if p = -k then c2 else 0), sumFrom_pt, sumFrom_pt]
    simp only [hc1, hc2]
    rw [show -k + 1 = 1 - k by ring]
    congr 1
    · split_ifs <;> first | rfl | omega
    · split_ifs <;> first | rfl | omega
  rw [hE]
  simp only [hh]
  ring

/-- **Lemma 5.1** (Wästlund, pp. 6–7). Suppose the trick is played with the adjacent cards `W_i` and
`E_j` (a leader's card highest in its sequence, taken as cheaply as possible; `Adjacent d i j`
says `E_j = W_i ± 1`). Then the diagonal sums of the remaining deal `d'` (size `n`, the paper's
`n − 1`) are, for `−n ≤ k ≤ n` (the paper states `−n + 1 < k < n − 1` for its `n = n + 1`):
`T'_k = T_k + 1` if `k > j − i`, `T_k − 1` if `k < j − i`, `T_k − A_{i,j}` if `k = j − i`.
The entrywise description (7), (9) is `lemma51_eq7`, `lemma51_entry`. -/
theorem lemma51 (hd : d ∈ deals (n + 1)) {d' : List Bool} {i j : Int} (hdel : IsDel n d d' i j)
    (hadj : Adjacent d i j) {k : Int} (hk1 : -(n : Int) ≤ k) (hk2 : k ≤ n) :
    (j - i < k → T n d' k = T (n + 1) d k + 1) ∧
    (k < j - i → T n d' k = T (n + 1) d k - 1) ∧
    (k = j - i → T n d' k = T (n + 1) d k - A (n + 1) d i j) := by
  have hi1 := hdel.i1
  have hi2 := hdel.i2
  have hj1 := hdel.j1
  have hj2 := hdel.j2
  obtain ⟨hP, hN⟩ := adjacent_facts hd hi1 hi2 hj1 hj2 hadj
  rw [lemma51_T_removed hd hdel hadj hk1 hk2]
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · have c2 : ¬ (i ≤ -k ∧ -k ≤ (n : Int)) := by omega
    simp only [c2, ↓reduceIte]
    by_cases hq : i + k ≤ (n : Int) + 1
    · have a := hN i (i + k) hi1 (by omega) (by omega) (by omega) le_rfl (by omega)
        (Or.inr (by omega))
      have c1 : ¬ (1 ≤ (n : Int) + 1 - k ∧ (n : Int) + 1 - k < i) := by omega
      simp only [c1, ↓reduceIte]
      omega
    · rw [A_out (by omega)]
      have c1 : (1 ≤ (n : Int) + 1 - k ∧ (n : Int) + 1 - k < i) := by omega
      simp only [c1, and_self, ↓reduceIte]
      have := hN ((n : Int) + 1 - k) (n + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (Or.inl (by omega))
      omega
  · by_cases hq : 1 ≤ i + k
    · have a := hP i (i + k) hi1 (by omega) hq (by omega) le_rfl (by omega) (Or.inr (by omega))
      have c1 : ¬ (1 ≤ (n : Int) + 1 - k ∧ (n : Int) + 1 - k < i) := by omega
      have c2 : ¬ (i ≤ -k ∧ -k ≤ (n : Int)) := by omega
      simp only [c1, c2, ↓reduceIte]
      omega
    · rw [A_out (by omega)]
      have c1 : ¬ (1 ≤ (n : Int) + 1 - k ∧ (n : Int) + 1 - k < i) := by omega
      have c2 : (i ≤ -k ∧ -k ≤ (n : Int)) := by omega
      simp only [c1, c2, and_self, ↓reduceIte]
      have := hP (1 - k) 1 (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
        (Or.inl (by omega))
      omega
  · have c1 : ¬ (1 ≤ (n : Int) + 1 - k ∧ (n : Int) + 1 - k < i) := by omega
    have c2 : ¬ (i ≤ -k ∧ -k ≤ (n : Int)) := by omega
    simp only [c1, c2, ↓reduceIte]
    have : i + k = j := by omega
    rw [this]
    omega

/-! ## Proposition 4.1: the normal lead maximizes the sum of the entries of `A'` -/

/-- The sum of all entries of the matrix `A` of a deal of size `n`. -/
def msum (n : Nat) (d : List Bool) : Int :=
  sumFrom (fun p => sumFrom (fun q => A n d p q) 1 n) 1 n

open Classical in
/-- **Normal reply of East** (§4.1 with the roles exchanged) to West's lead of `W_i` in `d`
(size `n + 1`): the smallest card that wins the trick (least `j` with `A i j = -1`), and the
smallest card (`j = 1`) if no card wins. -/
noncomputable def eReply (n : Nat) (d : List Bool) (i : Int) : Int :=
  if h : ∃ t : Nat, A (n + 1) d i ((t : Int) + 1) = -1 then (Nat.find h : Int) + 1 else 1

theorem eReply_spec (hd : d ∈ deals (n + 1)) {i : Int} (hi1 : 1 ≤ i) (hi2 : i ≤ (n : Int) + 1) :
    1 ≤ eReply n d i ∧ eReply n d i ≤ n + 1 ∧
    (A (n + 1) d i (n + 1) = -1 → A (n + 1) d i (eReply n d i) = -1 ∧
      ∀ q : Int, 1 ≤ q → q < eReply n d i → A (n + 1) d i q = 1) ∧
    (A (n + 1) d i (n + 1) = 1 → eReply n d i = 1) := by
  classical
  by_cases hcol : A (n + 1) d i (n + 1) = -1
  · have hex : ∃ t : Nat, A (n + 1) d i ((t : Int) + 1) = -1 :=
      ⟨n, hcol⟩
    have hspec := Nat.find_spec hex
    have hle : Nat.find hex ≤ n := Nat.find_min' hex hcol
    have hr : eReply n d i = (Nat.find hex : Int) + 1 := by unfold eReply; simp only [hex, ↓reduceDIte]
    rw [hr]
    refine ⟨by omega, by omega, fun _ => ⟨hspec, ?_⟩, fun h => by omega⟩
    intro q hq1 hq
    rcases A_pm hd hi1 (by omega) hq1 (by omega) with h | h
    · exact h
    · exfalso
      have hmin := Nat.find_min hex (m := (q - 1).toNat) (by omega)
      apply hmin
      have : ((q - 1).toNat : Int) + 1 = q := by omega
      rw [this]; exact h
  · have hcol' : A (n + 1) d i (n + 1) = 1 := by
      rcases A_pm hd hi1 hi2 (j := (n + 1 : Nat)) (by omega) le_rfl with h | h
      · push_cast at h; exact h
      · push_cast at h; exact absurd h hcol
    have hne : ¬ ∃ t : Nat, A (n + 1) d i ((t : Int) + 1) = -1 := by
      rintro ⟨t, ht⟩
      by_cases htn : t ≤ n
      · have := A_mono hd (i := i) (j := ((n + 1 : Nat) : Int)) (i' := i) (j' := (t : Int) + 1)
          hi1 le_rfl (by omega) (by omega) (by push_cast; omega) le_rfl (by push_cast; exact hcol')
        omega
      · rw [A_out (by omega)] at ht; omega
    have hr : eReply n d i = 1 := by unfold eReply; simp only [hne, ↓reduceDIte]
    rw [hr]
    exact ⟨le_rfl, by omega, fun h => absurd h hcol, fun _ => rfl⟩

/-- Deleting row `i` and column `j` of `A`: the sum of the remaining entries. -/
theorem msum_del {d' : List Bool} {i j : Int} (hdel : IsDel n d d' i j) :
    msum n d' = msum (n + 1) d - sumFrom (fun q => A (n + 1) d i q) 1 (n + 1)
      - sumFrom (fun p => A (n + 1) d p j) 1 (n + 1) + A (n + 1) d i j := by
  have hi1 := hdel.i1
  have hi2 := hdel.i2
  have hj1 := hdel.j1
  have hj2 := hdel.j2
  set G : Int → Int := fun p' =>
    sumFrom (fun q' => A (n + 1) d p' q') 1 (n + 1) - A (n + 1) d p' j with hG
  have e1 : ∀ p : Int, 1 ≤ p → p ≤ n →
      sumFrom (fun q => A n d' p q) 1 n = G (if p < i then p else p + 1) := by
    intro p hp1 hp2
    have := P82.sumFrom_del (fun q' => A (n + 1) d (if p < i then p else p + 1) q') hj1 hj2
    simp only [hG]
    rw [← this]
    apply sumFrom_congr
    intro q hq1 hq2
    rw [hdel.entry p q hp1 hp2 hq1 (by omega)]
  unfold msum
  rw [sumFrom_congr (f := fun p => sumFrom (fun q => A n d' p q) 1 n)
    (g := fun p => G (if p < i then p else p + 1)) (fun p h1 h2 => e1 p h1 (by omega)),
    P82.sumFrom_del G hi1 hi2]
  simp only [hG]
  rw [sumFrom_sub_fun]
  ring

/-! ### Profiles -/

theorem sum_stair (c : Int) : ∀ (m : Nat) (lo : Int),
    sumFrom (fun q => if q ≤ c then (1 : Int) else -1) lo m
      = 2 * max 0 (min (m : Int) (c + 1 - lo)) - m
  | 0, lo => by simp [sumFrom]
  | m + 1, lo => by
    simp only [sumFrom]
    rw [sum_stair c m (lo + 1)]
    push_cast
    split_ifs <;> omega

theorem C_mono {m : Nat} {d : List Bool} (hd : d ∈ deals m) {C : Int → Int} (hC : P82.Prof m d C)
    {p p' : Int} (hp1 : 1 ≤ p) (hpp : p ≤ p') (hp' : p' ≤ m) : C p ≤ C p' := by
  obtain ⟨a0, a1, a2⟩ := hC p hp1 (by omega)
  obtain ⟨b0, b1, b2⟩ := hC p' (by omega) hp'
  by_cases hc : C p = 0
  · omega
  · have h1 : A m d p (C p) = 1 := (a2 (C p) (by omega) a1).2 le_rfl
    have := A_mono hd (i := p) (j := C p) (i' := p') (j' := C p) hp1 hpp hp' (by omega) le_rfl a1 h1
    exact ((b2 (C p) (by omega) a1).1 this)

theorem rowsum_prof {m : Nat} {d : List Bool} (hd : d ∈ deals m) {C : Int → Int}
    (hC : P82.Prof m d C) {p : Int} (hp1 : 1 ≤ p) (hp2 : p ≤ m) :
    sumFrom (fun q => A m d p q) 1 m = 2 * C p - m := by
  obtain ⟨a0, a1, a2⟩ := hC p hp1 hp2
  have : sumFrom (fun q => A m d p q) 1 m = sumFrom (fun q => if q ≤ C p then (1 : Int) else -1) 1 m := by
    apply sumFrom_congr
    intro q hq1 hq2
    have := a2 q hq1 (by omega)
    rcases A_pm hd hp1 hp2 hq1 (by omega) with h | h <;> split_ifs <;> omega
  rw [this, sum_stair]
  omega

theorem colsum_prof {m : Nat} {d : List Bool} (hd : d ∈ deals m) {C : Int → Int}
    (hC : P82.Prof m d C) {j : Int} (hj1 : 1 ≤ j) (hj2 : j ≤ m) :
    sumFrom (fun p => A m d p j) 1 m = 2 * P82.Nc m C j - m := by
  have : sumFrom (fun p => A m d p j) 1 m =
      sumFrom (fun p => 2 * (if j ≤ C p then (1 : Int) else 0) - 1) 1 m := by
    apply sumFrom_congr
    intro p hp1 hp2
    obtain ⟨a0, a1, a2⟩ := hC p hp1 (by omega)
    have := a2 j hj1 hj2
    rcases A_pm hd (i := p) (j := j) hp1 (by omega) hj1 hj2 with h | h <;> split_ifs <;> omega
  rw [this, sumFrom_sub_fun, P82.sumFrom_mul_fun 2 (fun p => if j ≤ C p then (1 : Int) else 0),
    P82.sumFrom_const]
  unfold P82.Nc
  ring

/-- The sum of the entries of `A'` after the lead `W_i` and East's normal reply, in terms of the
row profile `C` of `A`. -/
theorem msum_lead (hd : d ∈ deals (n + 1)) {C : Int → Int} (hC : P82.Prof (n + 1) d C) {i : Int}
    (hi1 : 1 ≤ i) (hi2 : i ≤ (n : Int) + 1) :
    msum n (sub d i (eReply n d i)) =
      if C i < (n : Int) + 1 then
        msum (n + 1) d + 2 * ((n : Int) + 1) - 1 - 2 * (C i + P82.Nc (n + 1) C (C i + 1))
      else msum (n + 1) d + 1 - 2 * P82.Nc (n + 1) C 1 := by
  obtain ⟨r1, r2, r3, r4⟩ := eReply_spec hd hi1 hi2
  obtain ⟨c0, c1, c2⟩ := hC i hi1 (by omega)
  push_cast at c1
  have hdel := isDel_sub hd hi1 hi2 r1 r2
  rw [msum_del hdel]
  have hc2 := c2 (n + 1) (by omega) (by push_cast; omega)
  have row := rowsum_prof hd hC hi1 (by omega : i ≤ ((n + 1 : Nat) : Int))
  by_cases hlt : C i < (n : Int) + 1
  · simp only [hlt, ↓reduceIte]
    have hA : A (n + 1) d i (n + 1) = -1 := by
      rcases A_pm hd hi1 (by omega) (j := (n + 1 : Nat)) (by omega) le_rfl with h | h
      · push_cast at h; omega
      · push_cast at h; exact h
    obtain ⟨s1, s2⟩ := r3 hA
    have hr : eReply n d i = C i + 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := (c2 (eReply n d i) r1 (by omega)).2 (by omega)
        omega
      · have := s2 (C i + 1) (by omega) (by omega)
        have := (c2 (C i + 1) (by omega) (by omega)).1 this
        omega
    rw [hr] at s1 ⊢
    have col := colsum_prof hd hC (j := C i + 1) (by omega) (by push_cast; omega)
    push_cast at row col
    rw [row, col, s1]
    ring
  · simp only [hlt, ↓reduceIte]
    have hr := r4 (by
      rcases A_pm hd hi1 (by omega) (j := (n + 1 : Nat)) (by omega) le_rfl with h | h
      · push_cast at h; exact h
      · push_cast at h
        have := (c2 (n + 1) (by omega) (by omega)).1 (by omega)
        omega)
    rw [hr]
    have hA1 : A (n + 1) d i 1 = 1 := (c2 1 le_rfl (by omega)).2 (by omega)
    have col := colsum_prof hd hC (j := 1) le_rfl (by omega)
    push_cast at row col
    rw [row, col, hA1]
    have : C i = (n : Int) + 1 := by omega
    rw [this]
    ring

theorem exists_last (m : Int) (Q : Int → Prop) : ∀ (t : Nat) (i : Int), m - i = t → Q i →
    ∃ P : Int, i ≤ P ∧ P ≤ m ∧ Q P ∧ ∀ p : Int, P < p → p ≤ m → ¬ Q p := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro i hi hQ
    by_cases h : ∃ p : Int, i < p ∧ p ≤ m ∧ Q p
    · obtain ⟨p, hp1, hp2, hp3⟩ := h
      obtain ⟨P, h1, h2, h3, h4⟩ := ih (m - p).toNat (by omega) p (by omega) hp3
      exact ⟨P, by omega, h2, h3, h4⟩
    · refine ⟨i, le_rfl, by omega, hQ, fun p hp1 hp2 hp3 => h ⟨p, hp1, hp2, hp3⟩⟩

/-- **Proposition 4.1** (Wästlund, p. 6). West has the lead (deal `d` of size `n + 1`) and East
follows the normal strategy for playing second (`eReply`). Then the normal lead `i₀` maximizes
the sum of the entries of `A'`, the matrix of the remaining deal: for every lead `W_i`,
`Σ A'(after W_i) ≤ Σ A'(after W_{i₀})`. -/
theorem prop41 (hd : d ∈ deals (n + 1)) {i0 : Int} (hi0 : NormalLead n d i0) {i : Int}
    (hi1 : 1 ≤ i) (hi2 : i ≤ (n : Int) + 1) :
    msum n (sub d i (eReply n d i)) ≤ msum n (sub d i0 (eReply n d i0)) := by
  obtain ⟨hi01, hi02, hcase⟩ := hi0
  obtain ⟨C, hC⟩ := P82.exists_prof hd
  rw [msum_lead hd hC hi1 hi2, msum_lead hd hC hi01 hi02]
  have hCb : ∀ p : Int, 1 ≤ p → p ≤ (n : Int) + 1 →
      0 ≤ C p ∧ C p ≤ (n : Int) + 1 ∧ ∀ q : Int, 1 ≤ q → q ≤ (n : Int) + 1 →
        (A (n + 1) d p q = 1 ↔ q ≤ C p) := by
    intro p h1 h2
    have := hC p h1 (by omega)
    push_cast at this
    exact this
  have hmono : ∀ p p' : Int, 1 ≤ p → p ≤ p' → p' ≤ (n : Int) + 1 → C p ≤ C p' :=
    fun p p' h1 h2 h3 => C_mono hd hC h1 h2 (by omega)
  have Nanti : ∀ k k' : Int, k ≤ k' → P82.Nc (n + 1) C k' ≤ P82.Nc (n + 1) C k := by
    intro k k' hk
    unfold P82.Nc
    apply P82.sumFrom_mono
    intro p _ _
    split_ifs <;> omega
  by_cases h0 : C i0 < (n : Int) + 1
  · -- the normal lead is not a high card: second case of `NormalLead`
    rcases hcase with hN | ⟨hN', j0, hj01, hj02, M1, hminl⟩
    · have := (hCb 1 le_rfl (by omega)).2.2 (n + 1) (by omega) le_rfl
      have h1 := A_mono hd (i := 1) (j := ((n + 1 : Nat) : Int)) (i' := i0) (j' := (n + 1 : Nat))
        le_rfl hi01 (by omega) (by omega) le_rfl (by omega) (by push_cast; exact hN)
      have := ((hCb i0 hi01 hi02).2.2 (n + 1) (by omega) le_rfl).1 (by push_cast at h1; exact h1)
      omega
    have hmin' : ∀ p q : Int, 1 ≤ p → p ≤ (n : Int) + 1 → 1 ≤ q → q ≤ (n : Int) + 1 →
        A (n + 1) d p q = -1 → C i0 + 1 - i0 ≤ q - p := by
      intro p q hp1 hp2 hq1 hq2 hpq
      have a1 : A (n + 1) d i0 (C i0 + 1) = -1 := by
        rcases A_pm hd hi01 hi02 (j := C i0 + 1) (by have := (hCb i0 hi01 hi02).1; omega)
          (by omega) with h | h
        · have := ((hCb i0 hi01 hi02).2.2 (C i0 + 1) (by have := (hCb i0 hi01 hi02).1; omega)
            (by omega)).1 h
          omega
        · exact h
      have a2 : j0 ≤ C i0 + 1 := by
        have := hminl i0 (C i0 + 1) hi01 hi02 (by have := (hCb i0 hi01 hi02).1; omega)
          (by omega) a1
        have h3 : C i0 + 1 ≤ j0 := by
          by_contra hc
          have := ((hCb i0 hi01 hi02).2.2 j0 hj01 hj02).2 (by omega)
          omega
        omega
      have h3 : C i0 + 1 ≤ j0 := by
        by_contra hc
        have := ((hCb i0 hi01 hi02).2.2 j0 hj01 hj02).2 (by omega)
        omega
      have := hminl p q hp1 hp2 hq1 hq2 hpq
      omega
    by_cases hlt : C i < (n : Int) + 1
    · simp only [hlt, h0, ite_true]
      -- last row `P` whose profile does not exceed that of `i`
      obtain ⟨P, hP1, hP2, hP3, hP4⟩ :=
        exists_last ((n : Int) + 1) (fun p => C p ≤ C i) ((n + 1 : Int) - i).toNat i
          (by omega) le_rfl
      have hCP := (hCb P (by omega) hP2)
      have a1 : A (n + 1) d P (C i + 1) = -1 := by
        rcases A_pm hd (by omega) hP2 (j := C i + 1) (by have := (hCb i hi1 hi2).1; omega)
          (by omega) with h | h
        · have := (hCb P (by omega) hP2).2.2 (C i + 1) (by have := (hCb i hi1 hi2).1; omega)
            (by omega) |>.1 h
          omega
        · exact h
      have key := hmin' P (C i + 1) (by omega) hP2 (by have := (hCb i hi1 hi2).1; omega)
        (by omega) a1
      -- counting
      have cnt1 : ((n : Int) + 1 - P) ≤ P82.Nc (n + 1) C (C i + 1) := by
        have h1 := sumFrom_gt P 1 (n + 1)
        have h2 : sumFrom (fun p => if P < p then (1 : Int) else 0) 1 (n + 1) ≤
            P82.Nc (n + 1) C (C i + 1) := by
          unfold P82.Nc
          apply P82.sumFrom_mono
          intro p hp1 hp2
          push_cast at hp2
          by_cases hpP : P < p
          · have := hP4 p hpP (by omega)
            simp only [hpP, ite_true]
            split_ifs <;> omega
          · simp only [hpP, ite_false]
            split_ifs <;> omega
        push_cast at h1
        omega
      have cnt2 : P82.Nc (n + 1) C (C i0 + 1) ≤ (n : Int) + 1 - i0 := by
        have h1 := sumFrom_gt i0 1 (n + 1)
        have h2 : P82.Nc (n + 1) C (C i0 + 1) ≤
            sumFrom (fun p => if i0 < p then (1 : Int) else 0) 1 (n + 1) := by
          unfold P82.Nc
          apply P82.sumFrom_mono
          intro p hp1 hp2
          push_cast at hp2
          by_cases hpP : i0 < p
          · simp only [hpP, ite_true]
            split_ifs <;> omega
          · have := hmono p i0 hp1 (by omega) hi02
            simp only [hpP, ite_false]
            split_ifs <;> omega
        push_cast at h1
        omega
      omega
    · simp only [hlt, h0, ite_true, ite_false]
      have := Nanti 1 (C i0 + 1) (by have := (hCb i0 hi01 hi02).1; omega)
      omega
  · -- the normal lead is a high card, hence so is every card
    have hCi0 : C i0 = (n : Int) + 1 := by have := (hCb i0 hi01 hi02).2.1; omega
    have hall : A (n + 1) d 1 (n + 1) = 1 := by
      rcases hcase with hN | ⟨hN', j0, hj01, hj02, M1, hminl⟩
      · exact hN
      · exfalso
        have := ((hCb i0 hi01 hi02).2.2 j0 hj01 hj02).2 (by omega)
        omega
    have hCi : C i = (n : Int) + 1 := by
      have h1 := A_mono hd (i := 1) (j := ((n + 1 : Nat) : Int)) (i' := i) (j' := (n + 1 : Nat))
        le_rfl hi1 (by omega) (by omega) le_rfl (by omega) (by push_cast; exact hall)
      have := ((hCb i hi1 hi2).2.2 (n + 1) (by omega) le_rfl).1 (by push_cast at h1; exact h1)
      have := (hCb i hi1 hi2).2.1
      omega
    simp only [hCi, hCi0, lt_irrefl, ite_false]
    exact le_rfl

end Normal
end Paper
end Whist
