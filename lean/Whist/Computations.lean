import Whist.Fast

/-!
# Kernel-checked computations

Every proof here is `decide +kernel`: the kernel itself evaluates the `Decidable` instance
(no `native_decide`, no compiled code is trusted).
-/

namespace Whist

/-! Single deals, directly on the minimax `V`. -/

theorem value_246 : value [2, 4, 6] [1, 3, 5] = 1 := by decide +kernel
theorem value_346 : value [3, 4, 6] [1, 2, 5] = 1 := by decide +kernel
theorem value_2468 : value [2, 4, 6, 8] [1, 3, 5, 7] = 0 := by decide +kernel

/-! `Σ_{L ⊆ {1..2n}, |L| = n} V(L, Lᶜ)`: `n ≤ 4` directly on `V`. -/

theorem dealSum_1 : dealSum 1 = 0 := by decide +kernel
theorem dealSum_2 : dealSum 2 = -2 := by decide +kernel
theorem dealSum_3 : dealSum 3 = -4 := by decide +kernel
theorem dealSum_4 : dealSum 4 = -24 := by decide +kernel

/-! `n = 5, 6` through the memoized evaluator, which `fastSum_eq` proves equal to `dealSum`. -/

theorem dealSum_5 : dealSum 5 = -72 := by
  rw [← fastSum_eq]; decide +kernel
theorem dealSum_6 : dealSum 6 = -338 := by
  rw [← fastSum_eq]; decide +kernel

end Whist
