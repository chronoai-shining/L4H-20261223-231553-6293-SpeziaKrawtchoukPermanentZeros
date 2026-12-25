import SpeziaOrder41OuterInput

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder41
open SpeziaOrder41OuterInput

theorem outerLeaf16 : SpeziaCore.treeMod 31 [30, -14, 14, 6, -6, -6, 6, 14, -14, -2, -2, -14, 14, 6, -6, -6, 6, 14, -14, -2] outerSuffix = 3 := by
  decide +kernel

theorem outerLeaf17 : SpeziaCore.treeMod 31 [21, -7, 9, 9, -7, -7, 9, 9, -7, -11, -11, -7, 9, 9, -7, -7, 9, 9, -7, -11] outerSuffix = 9 := by
  decide +kernel

theorem outerLeaf18 : SpeziaCore.treeMod 31 [25, -25, 6, 6, -2, -10, 6, 22, -3, 3, -7, -25, 6, 6, -2, -10, 6, 22, -3, 3] outerSuffix = 0 := by
  decide +kernel

theorem outerLeaf19 : SpeziaCore.treeMod 31 [16, -18, 1, 9, -3, -11, 9, 17, 4, -6, -16, -18, 1, 9, -3, -11, 9, 17, 4, -6] outerSuffix = 20 := by
  decide +kernel

theorem outerLeaf20 : SpeziaCore.treeMod 31 [39, -17, 14, -2, -2, -2, -2, 14, -17, 7, 7, -17, 14, -2, -2, -2, -2, 14, -17, 7] outerSuffix = 11 := by
  decide +kernel

theorem outerLeaf21 : SpeziaCore.treeMod 31 [30, -10, 9, 1, -3, -3, 1, 9, -10, -2, -2, -10, 9, 1, -3, -3, 1, 9, -10, -2] outerSuffix = 27 := by
  decide +kernel

theorem outerLeaf22 : SpeziaCore.treeMod 31 [34, -28, 6, -2, 2, -6, -2, 22, -6, 12, 2, -28, 6, -2, 2, -6, -2, 22, -6, 12] outerSuffix = 26 := by
  decide +kernel

theorem outerLeaf23 : SpeziaCore.treeMod 31 [25, -21, 1, 1, 1, -7, 1, 17, 1, 3, -7, -21, 1, 1, 1, -7, 1, 17, 1, 3] outerSuffix = 13 := by
  decide +kernel

theorem outerLeaf24 : SpeziaCore.treeMod 31 [28, 0, 28, 0, -12, 0, 12, 0, -28, 0, -4, 0, 28, 0, -12, 0, 12, 0, -28, 0] outerSuffix = 0 := by
  decide +kernel

theorem outerLeaf25 : SpeziaCore.treeMod 31 [19, 7, 23, 3, -13, -1, 15, -5, -21, -9, -13, 7, 23, 3, -13, -1, 15, -5, -21, -9] outerSuffix = 21 := by
  decide +kernel

theorem outerLeaf26 : SpeziaCore.treeMod 31 [23, -11, 20, 0, -8, -4, 12, 8, -17, 5, -9, -11, 20, 0, -8, -4, 12, 8, -17, 5] outerSuffix = 18 := by
  decide +kernel

theorem outerLeaf27 : SpeziaCore.treeMod 31 [14, -4, 15, 3, -9, -5, 15, 3, -10, -4, -18, -4, 15, 3, -9, -5, 15, 3, -10, -4] outerSuffix = 13 := by
  decide +kernel

theorem outerLeaf28 : SpeziaCore.treeMod 31 [37, -3, 28, -8, -8, 4, 4, 0, -31, 9, 5, -3, 28, -8, -8, 4, 4, 0, -31, 9] outerSuffix = 27 := by
  decide +kernel

theorem outerLeaf29 : SpeziaCore.treeMod 31 [28, 4, 23, -5, -9, 3, 7, -5, -24, 0, -4, 4, 23, -5, -9, 3, 7, -5, -24, 0] outerSuffix = 22 := by
  decide +kernel

theorem outerLeaf30 : SpeziaCore.treeMod 31 [32, -14, 20, -8, -4, 0, 4, 8, -20, 14, 0, -14, 20, -8, -4, 0, 4, 8, -20, 14] outerSuffix = 15 := by
  decide +kernel

theorem outerLeaf31 : SpeziaCore.treeMod 31 [23, -7, 15, -5, -5, -1, 7, 3, -13, 5, -9, -7, 15, -5, -5, -1, 7, 3, -13, 5] outerSuffix = 1 := by
  decide +kernel

end SpeziaOrder41
