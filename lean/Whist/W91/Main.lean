import Whist.W91.Game
import Whist.W91.Symm
import Whist.W91.P82
import Whist.W91.CaseI
import Whist.W91.CaseII
import Whist.W91.CaseIII
import Whist.W91.CaseIV

/-!
# Wästlund's Theorems 8.1 + 9.1 for every deal: `WastlundHyp` is a theorem

`value n`: every deal of size `n` has `V = F n H`. Induction on `n`:
* West's lower bound is `coreLead` (Theorem 8.2 if `H = H̲`, else cases I–IV);
* the upper bound is `coreSecond` applied to the swapped deal (East's view), using `H ↦ −H`.
-/

namespace Whist
namespace W91

variable {n : Nat} {d : List Bool}

theorem class_of_H_eq_Hhi (hne : Hlo n d ≠ Hhi n d) (h : H n d = Hhi n d) :
    ClassI n d ∨ ClassII n d ∨ ClassIII n d ∨ ClassIV n d := by
  unfold H at h
  rw [if_neg hne] at h
  unfold ClassI ClassII ClassIII ClassIV
  cases hE : eastAce n d <;> cases h1 : condW1 n d <;> cases h2 : condW2 n d <;>
    cases h3 : condW3 n d <;> cases e1 : condE1 n d <;> cases e2 : condE2 n d <;>
    cases e3 : condE3 n d <;> simp_all

theorem coreLead (hd : d ∈ deals (n + 1)) : LeadGe n d (F (n + 1) (H (n + 1) d)) := by
  rcases H_mem (n + 1) d with h | h
  · rw [h]; exact P82Lead hd
  by_cases hne : Hlo (n + 1) d = Hhi (n + 1) d
  · rw [h, ← hne]; exact P82Lead hd
  rw [h]
  have hs := (Hbars_split hd hne).1
  by_cases hpar : ((n : Int) + 1 + Hhi (n + 1) d) % 2 = 0
  · rcases class_of_H_eq_Hhi hne h with c | c | c | c
    · exact CaseI_W hd hne c hpar
    · exact CaseII_W hd hne c hpar
    · exact CaseIII_W hd hne c hpar
    · exact CaseIV_W hd hne c hpar
  · have e : F (n + 1) (Hhi (n + 1) d) = F (n + 1) (Hlo (n + 1) d) := by unfold F; omega
    rw [e]; exact P82Lead hd

theorem coreSecond (hd : d ∈ deals (n + 1)) : SecondGe n d (G (n + 1) (H (n + 1) d)) := by
  rcases H_mem (n + 1) d with h | h
  · rw [h]; exact P82Second hd
  by_cases hne : Hlo (n + 1) d = Hhi (n + 1) d
  · rw [h, ← hne]; exact P82Second hd
  rw [h]
  have hs := (Hbars_split hd hne).1
  by_cases hpar : ((n : Int) + 1 + Hlo (n + 1) d) % 2 = 0
  · rcases class_of_H_eq_Hhi hne h with c | c | c | c
    · exact CaseI_E hd hne c hpar
    · exact CaseII_E hd hne c hpar
    · exact CaseIII_E hd hne c hpar
    · exact CaseIV_E hd hne c hpar
  · have e : G (n + 1) (Hhi (n + 1) d) = G (n + 1) (Hlo (n + 1) d) := by unfold G F; omega
    rw [e]; exact P82Second hd

/-- West's payoff in the swapped deal is minus West's payoff in the original. -/
theorem payD_map_not {d' : List Bool} {i j : Int} (h : IsDel n d d' i j) :
    payD n (d.map not) (d'.map not) j i = -payD n d d' i j := by
  unfold payD
  rw [A_map_not h.mem, H_map_not h.mem']
  have hi1 := h.i1; have hi2 := h.i2; have hj1 := h.j1; have hj2 := h.j2
  rcases A_pm h.mem (i := i) (j := j) hi1 (by omega) hj1 (by omega) with e | e <;>
    rw [e] <;> simp <;> ring

/-- `V = F n H` on every deal of size `n`. -/
def Value (n : Nat) : Prop := ∀ d ∈ deals n, V n (leaderHand d) (followerHand d) = F n (H n d)

theorem value_zero : Value 0 := by
  intro d hd
  have : d = [] := List.eq_nil_of_length_eq_zero (by simpa using (mem_deals.1 hd).1)
  subst this
  decide

theorem payV_eq (ih : Value n) (hd : d ∈ deals (n + 1)) {i j : Int} (hi1 : 1 ≤ i)
    (hi2 : i ≤ n + 1) (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) :
    payV n d i j = payD n d (sub d i j) i j := by
  have hs := isDel_sub hd hi1 hi2 hj1 hj2
  have e1 := ih _ hs.mem'
  have e2 := ih _ (map_not_mem_deals hs.mem')
  rw [leaderHand_map_not, followerHand_map_not, H_map_not hs.mem'] at e2
  unfold payV payD
  rw [e1, e2]

theorem value_succ (ih : Value n) : Value (n + 1) := by
  intro d hd
  apply le_antisymm
  · apply V_le hd
    intro i hi1 hi2
    obtain ⟨j, hj1, hj2, hj⟩ := coreSecond (map_not_mem_deals hd) i hi1 hi2
    refine ⟨j, hj1, hj2, ?_⟩
    have hs := isDel_sub hd hi1 hi2 hj1 hj2
    have key := hj _ (isDel_map_not hs)
    rw [H_map_not hd, payD_map_not hs] at key
    rw [payV_eq ih hd hi1 hi2 hj1 hj2]
    unfold G at key
    rw [neg_neg] at key
    omega
  · apply V_ge hd
    obtain ⟨i, hi1, hi2, hi⟩ := coreLead hd
    exact ⟨i, hi1, hi2, fun j hj1 hj2 => by
      rw [payV_eq ih hd hi1 hi2 hj1 hj2]
      exact hi j hj1 hj2 _ (isDel_sub hd hi1 hi2 hj1 hj2)⟩

theorem value : ∀ n, Value n
  | 0 => value_zero
  | n + 1 => value_succ (value n)

/-- **Wästlund's Theorems 8.1 + 9.1 hold for every deal.** -/
theorem wastlundHyp : WastlundHyp := by
  intro n d hd
  have e1 := value n d hd
  have e2 := value n _ (map_not_mem_deals hd)
  rw [leaderHand_map_not, followerHand_map_not, H_map_not hd] at e2
  refine ⟨?_, ?_⟩
  · rw [e1]; rfl
  · rw [e2]; unfold F; omega

end W91

/-! ## Consequences, now unconditional -/

/-- **L0:** `Σ_deals V(L, Lᶜ) = −#{n + H odd}`, i.e. `S̄_n = −P_n`, for every `n`. -/
theorem dealSum_eq_neg_count_oddH' (n : Nat) : dealSum n = -(dealCount n (oddH n) : Int) :=
  dealSum_eq_neg_count_oddH W91.wastlundHyp n

/-- **L0 + (★)** for every `n`. -/
theorem dealSum_decomposition' (n : Nat) :
    dealSum n = -((dealCount n (gc n) : Int) - dealCount n (fun d => zeroCase n d && aceW n d == 1)
      - dealCount n (fun d => exc n d && gc n d) + dealCount n (fun d => exc n d && !gc n d)) :=
  dealSum_decomposition W91.wastlundHyp n

end Whist
