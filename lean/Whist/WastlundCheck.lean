import Whist.Wastlund
import Whist.Fast

/-!
# `WastlundHyp` holds for every deal with `n ≤ 6` (kernel-checked)

For each `n ≤ 6`, the kernel evaluates both game values of every deal through the memoized
table of `Whist/Fast.lean` (proved equal to `V` by `table_get`) and compares them with
Wästlund's formula. No `native_decide`.
-/

namespace Whist

/-- The two equations of `HypAt`, given the two game values. -/
def hypBool (n : Nat) (d : List Bool) (vWest vEast : Int) : Bool :=
  vWest == 2 * ((n + H n d) / 2) - n && vEast == -(2 * ((n + H n d + 1) / 2) - n)

/-- Check `HypAt n d` on every deal of size `n`, with `V` evaluated through `table n`.
(`d.map not` swaps the hands, so it is the deal with East on lead.) -/
def checkHyp (n : Nat) : Bool :=
  (deals n).all fun d => hypBool n d ((table n).get d) ((table n).get (d.map not))

theorem checkHyp_sound {n : Nat} (h : checkHyp n = true) : ∀ d ∈ deals n, HypAt n d := by
  intro d hd
  have h1 := List.all_eq_true.1 h d hd
  rw [table_get n d hd, table_get n _ (map_not_mem_deals hd), leaderHand_map_not,
    followerHand_map_not] at h1
  simp only [hypBool, Bool.and_eq_true, beq_iff_eq] at h1
  exact h1

theorem checkHyp_0 : checkHyp 0 = true := by decide +kernel
theorem checkHyp_1 : checkHyp 1 = true := by decide +kernel
theorem checkHyp_2 : checkHyp 2 = true := by decide +kernel
theorem checkHyp_3 : checkHyp 3 = true := by decide +kernel
theorem checkHyp_4 : checkHyp 4 = true := by decide +kernel
theorem checkHyp_5 : checkHyp 5 = true := by decide +kernel
theorem checkHyp_6 : checkHyp 6 = true := by decide +kernel

/-- **Theorems 8.1 + 9.1 hold for every deal with `n ≤ 6`**, checked by the kernel against the
full minimax `V`. -/
theorem wastlundHyp_le_6 : ∀ n ≤ 6, ∀ d ∈ deals n, HypAt n d := by
  intro n hn
  match n, hn with
  | 0, _ => exact checkHyp_sound checkHyp_0
  | 1, _ => exact checkHyp_sound checkHyp_1
  | 2, _ => exact checkHyp_sound checkHyp_2
  | 3, _ => exact checkHyp_sound checkHyp_3
  | 4, _ => exact checkHyp_sound checkHyp_4
  | 5, _ => exact checkHyp_sound checkHyp_5
  | 6, _ => exact checkHyp_sound checkHyp_6

end Whist
