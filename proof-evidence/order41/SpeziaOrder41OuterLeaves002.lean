import SpeziaOrder41OuterInput

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder41
open SpeziaOrder41OuterInput

theorem outerLeaf32 : SpeziaCore.treeMod 31 [41, 3, 0, 8, 4, -4, -8, 0, -3, -9, 9, 3, 0, 8, 4, -4, -8, 0, -3, -9] outerSuffix = 9 := by
  decide +kernel

theorem outerLeaf33 : SpeziaCore.treeMod 31 [32, 10, -5, 11, 3, -5, -5, -5, 4, -18, 0, 10, -5, 11, 3, -5, -5, -5, 4, -18] outerSuffix = 7 := by
  decide +kernel

theorem outerLeaf34 : SpeziaCore.treeMod 31 [36, -8, -8, 8, 8, -8, -8, 8, 8, -4, 4, -8, -8, 8, 8, -8, -8, 8, 8, -4] outerSuffix = 21 := by
  decide +kernel

theorem outerLeaf35 : SpeziaCore.treeMod 31 [27, -1, -13, 11, 7, -9, -5, 3, 15, -13, -5, -1, -13, 11, 7, -9, -5, 3, 15, -13] outerSuffix = 21 := by
  decide +kernel

theorem outerLeaf36 : SpeziaCore.treeMod 31 [50, 0, 0, 0, 8, 0, -16, 0, -6, 0, 18, 0, 0, 0, 8, 0, -16, 0, -6, 0] outerSuffix = 2 := by
  decide +kernel

theorem outerLeaf37 : SpeziaCore.treeMod 31 [41, 7, -5, 3, 7, -1, -13, -5, 1, -9, 9, 7, -5, 3, 7, -1, -13, -5, 1, -9] outerSuffix = 30 := by
  decide +kernel

theorem outerLeaf38 : SpeziaCore.treeMod 31 [45, -11, -8, 0, 12, -4, -16, 8, 5, 5, 13, -11, -8, 0, 12, -4, -16, 8, 5, 5] outerSuffix = 2 := by
  decide +kernel

theorem outerLeaf39 : SpeziaCore.treeMod 31 [36, -4, -13, 3, 11, -5, -13, 3, 12, -4, 4, -4, -13, 3, 11, -5, -13, 3, 12, -4] outerSuffix = 17 := by
  decide +kernel

theorem outerLeaf40 : SpeziaCore.treeMod 31 [39, 17, 14, 2, -2, 2, -2, -14, -17, -7, 7, 17, 14, 2, -2, 2, -2, -14, -17, -7] outerSuffix = 13 := by
  decide +kernel

theorem outerLeaf41 : SpeziaCore.treeMod 31 [30, 24, 9, 5, -3, 1, 1, -19, -10, -16, -2, 24, 9, 5, -3, 1, 1, -19, -10, -16] outerSuffix = 23 := by
  decide +kernel

theorem outerLeaf42 : SpeziaCore.treeMod 31 [34, 6, 6, 2, 2, -2, -2, -6, -6, -2, 2, 6, 6, 2, 2, -2, -2, -6, -6, -2] outerSuffix = 20 := by
  decide +kernel

theorem outerLeaf43 : SpeziaCore.treeMod 31 [25, 13, 1, 5, 1, -3, 1, -11, 1, -11, -7, 13, 1, 5, 1, -3, 1, -11, 1, -11] outerSuffix = 24 := by
  decide +kernel

theorem outerLeaf44 : SpeziaCore.treeMod 31 [48, 14, 14, -6, 2, 6, -10, -14, -20, 2, 16, 14, 14, -6, 2, 6, -10, -14, -20, 2] outerSuffix = 14 := by
  decide +kernel

theorem outerLeaf45 : SpeziaCore.treeMod 31 [39, 21, 9, -3, 1, 5, -7, -19, -13, -7, 7, 21, 9, -3, 1, 5, -7, -19, -13, -7] outerSuffix = 24 := by
  decide +kernel

theorem outerLeaf46 : SpeziaCore.treeMod 31 [43, 3, 6, -6, 6, 2, -10, -6, -9, 7, 11, 3, 6, -6, 6, 2, -10, -6, -9, 7] outerSuffix = 25 := by
  decide +kernel

theorem outerLeaf47 : SpeziaCore.treeMod 31 [34, 10, 1, -3, 5, 1, -7, -11, -2, -2, 2, 10, 1, -3, 5, 1, -7, -11, -2, -2] outerSuffix = 2 := by
  decide +kernel

end SpeziaOrder41
