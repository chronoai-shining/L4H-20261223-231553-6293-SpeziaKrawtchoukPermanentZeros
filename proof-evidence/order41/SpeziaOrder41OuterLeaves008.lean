import SpeziaOrder41OuterInput

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder41
open SpeziaOrder41OuterInput

theorem outerLeaf128 : SpeziaCore.treeMod 31 [23, -7, -5, -3, -1, 1, 3, 5, 7, 9, -9, -7, -5, -3, -1, 1, 3, 5, 7, 9] outerSuffix = 13 := by
  decide +kernel

theorem outerLeaf129 : SpeziaCore.treeMod 31 [14, 0, -10, 0, -2, 0, 6, 0, 14, 0, -18, 0, -10, 0, -2, 0, 6, 0, 14, 0] outerSuffix = 24 := by
  decide +kernel

theorem outerLeaf130 : SpeziaCore.treeMod 31 [18, -18, -13, -3, 3, -3, 3, 13, 18, 14, -14, -18, -13, -3, 3, -3, 3, 13, 18, 14] outerSuffix = 15 := by
  decide +kernel

theorem outerLeaf131 : SpeziaCore.treeMod 31 [9, -11, -18, 0, 2, -4, 6, 8, 25, 5, -23, -11, -18, 0, 2, -4, 6, 8, 25, 5] outerSuffix = 1 := by
  decide +kernel

theorem outerLeaf132 : SpeziaCore.treeMod 31 [32, -10, -5, -11, 3, 5, -5, 5, 4, 18, 0, -10, -5, -11, 3, 5, -5, 5, 4, 18] outerSuffix = 11 := by
  decide +kernel

theorem outerLeaf133 : SpeziaCore.treeMod 31 [23, -3, -10, -8, 2, 4, -2, 0, 11, 9, -9, -3, -10, -8, 2, 4, -2, 0, 11, 9] outerSuffix = 2 := by
  decide +kernel

theorem outerLeaf134 : SpeziaCore.treeMod 31 [27, -21, -13, -11, 7, 1, -5, 13, 15, 23, -5, -21, -13, -11, 7, 1, -5, 13, 15, 23] outerSuffix = 4 := by
  decide +kernel

theorem outerLeaf135 : SpeziaCore.treeMod 31 [18, -14, -18, -8, 6, 0, -2, 8, 22, 14, -14, -14, -18, -8, 6, 0, -2, 8, 22, 14] outerSuffix = 17 := by
  decide +kernel

theorem outerLeaf136 : SpeziaCore.treeMod 31 [21, 7, 9, -9, -7, 7, 9, -9, -7, 11, -11, 7, 9, -9, -7, 7, 9, -9, -7, 11] outerSuffix = 11 := by
  decide +kernel

theorem outerLeaf137 : SpeziaCore.treeMod 31 [12, 14, 4, -6, -8, 6, 12, -14, 0, 2, -20, 14, 4, -6, -8, 6, 12, -14, 0, 2] outerSuffix = 8 := by
  decide +kernel

theorem outerLeaf138 : SpeziaCore.treeMod 31 [16, -4, 1, -9, -3, 3, 9, -1, 4, 16, -16, -4, 1, -9, -3, 3, 9, -1, 4, 16] outerSuffix = 7 := by
  decide +kernel

theorem outerLeaf139 : SpeziaCore.treeMod 31 [7, 3, -4, -6, -4, 2, 12, -6, 11, 7, -25, 3, -4, -6, -4, 2, 12, -6, 11, 7] outerSuffix = 5 := by
  decide +kernel

theorem outerLeaf140 : SpeziaCore.treeMod 31 [30, 4, 9, -17, -3, 11, 1, -9, -10, 20, -2, 4, 9, -17, -3, 11, 1, -9, -10, 20] outerSuffix = 17 := by
  decide +kernel

theorem outerLeaf141 : SpeziaCore.treeMod 31 [21, 11, 4, -14, -4, 10, 4, -14, -3, 11, -11, 11, 4, -14, -4, 10, 4, -14, -3, 11] outerSuffix = 8 := by
  decide +kernel

theorem outerLeaf142 : SpeziaCore.treeMod 31 [25, -7, 1, -17, 1, 7, 1, -1, 1, 25, -7, -7, 1, -17, 1, 7, 1, -1, 1, 25] outerSuffix = 10 := by
  decide +kernel

theorem outerLeaf143 : SpeziaCore.treeMod 31 [16, 0, -4, -14, 0, 6, 4, -6, 8, 16, -16, 0, -4, -14, 0, 6, 4, -6, 8, 16] outerSuffix = 5 := by
  decide +kernel

end SpeziaOrder41
