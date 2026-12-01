import Blind.Game

namespace Blind

-- Examples from the problem statement (L's cards first).
example : S [8, 7, 6, 5] [4, 3, 2, 1] = 4 := by decide +kernel
example : S [4, 3, 2, 1] [8, 7, 6, 5] = -4 := by decide +kernel

example : S [6, 4, 2] [5, 3, 1] = 1 := by decide +kernel
example : S [6, 4, 3] [5, 2, 1] = 1 := by decide +kernel
example : S [8, 6, 4, 2] [7, 5, 3, 1] = 0 := by decide +kernel

-- Number of deals is C(2n, n).
example : (deals 4).length = 70 := by decide +kernel

-- Sum of S over all deals of 1..2n.
example : sumS 1 = 0 := by decide +kernel
example : sumS 2 = -2 := by decide +kernel
example : sumS 3 = -4 := by decide +kernel
example : sumS 4 = -24 := by decide +kernel

end Blind
