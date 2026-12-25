import SpeziaOrder41OuterInput

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder41
open SpeziaOrder41OuterInput

theorem outerLeaf0 : SpeziaCore.treeMod 31 [32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] outerSuffix = 10 := by
  decide +kernel

theorem outerLeaf1 : SpeziaCore.treeMod 31 [23, 7, -5, 3, -1, -1, 3, -5, 7, -9, -9, 7, -5, 3, -1, -1, 3, -5, 7, -9] outerSuffix = 30 := by
  decide +kernel

theorem outerLeaf2 : SpeziaCore.treeMod 31 [27, -11, -8, 0, 4, -4, 0, 8, 11, 5, -5, -11, -8, 0, 4, -4, 0, 8, 11, 5] outerSuffix = 8 := by
  decide +kernel

theorem outerLeaf3 : SpeziaCore.treeMod 31 [18, -4, -13, 3, 3, -5, 3, 3, 18, -4, -14, -4, -13, 3, 3, -5, 3, 3, 18, -4] outerSuffix = 16 := by
  decide +kernel

theorem outerLeaf4 : SpeziaCore.treeMod 31 [41, -3, 0, -8, 4, 4, -8, 0, -3, 9, 9, -3, 0, -8, 4, 4, -8, 0, -3, 9] outerSuffix = 24 := by
  decide +kernel

theorem outerLeaf5 : SpeziaCore.treeMod 31 [32, 4, -5, -5, 3, 3, -5, -5, 4, 0, 0, 4, -5, -5, 3, 3, -5, -5, 4, 0] outerSuffix = 15 := by
  decide +kernel

theorem outerLeaf6 : SpeziaCore.treeMod 31 [36, -14, -8, -8, 8, 0, -8, 8, 8, 14, 4, -14, -8, -8, 8, 0, -8, 8, 8, 14] outerSuffix = 0 := by
  decide +kernel

theorem outerLeaf7 : SpeziaCore.treeMod 31 [27, -7, -13, -5, 7, -1, -5, 3, 15, 5, -5, -7, -13, -5, 7, -1, -5, 3, 15, 5] outerSuffix = 8 := by
  decide +kernel

theorem outerLeaf8 : SpeziaCore.treeMod 31 [30, 14, 14, -6, -6, 6, 6, -14, -14, 2, -2, 14, 14, -6, -6, 6, 6, -14, -14, 2] outerSuffix = 25 := by
  decide +kernel

theorem outerLeaf9 : SpeziaCore.treeMod 31 [21, 21, 9, -3, -7, 5, 9, -19, -7, -7, -11, 21, 9, -3, -7, 5, 9, -19, -7, -7] outerSuffix = 20 := by
  decide +kernel

theorem outerLeaf10 : SpeziaCore.treeMod 31 [25, 3, 6, -6, -2, 2, 6, -6, -3, 7, -7, 3, 6, -6, -2, 2, 6, -6, -3, 7] outerSuffix = 2 := by
  decide +kernel

theorem outerLeaf11 : SpeziaCore.treeMod 31 [16, 10, 1, -3, -3, 1, 9, -11, 4, -2, -16, 10, 1, -3, -3, 1, 9, -11, 4, -2] outerSuffix = 15 := by
  decide +kernel

theorem outerLeaf12 : SpeziaCore.treeMod 31 [39, 11, 14, -14, -2, 10, -2, -14, -17, 11, 7, 11, 14, -14, -2, 10, -2, -14, -17, 11] outerSuffix = 18 := by
  decide +kernel

theorem outerLeaf13 : SpeziaCore.treeMod 31 [30, 18, 9, -11, -3, 9, 1, -19, -10, 2, -2, 18, 9, -11, -3, 9, 1, -19, -10, 2] outerSuffix = 8 := by
  decide +kernel

theorem outerLeaf14 : SpeziaCore.treeMod 31 [34, 0, 6, -14, 2, 6, -2, -6, -6, 16, 2, 0, 6, -14, 2, 6, -2, -6, -6, 16] outerSuffix = 0 := by
  decide +kernel

theorem outerLeaf15 : SpeziaCore.treeMod 31 [25, 7, 1, -11, 1, 5, 1, -11, 1, 7, -7, 7, 1, -11, 1, 5, 1, -11, 1, 7] outerSuffix = 20 := by
  decide +kernel

end SpeziaOrder41
