import SpeziaOrder41OuterInput

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder41
open SpeziaOrder41OuterInput

theorem outerLeaf256 : SpeziaCore.treeMod 31 [31, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1] outerSuffix = 5 := by
  decide +kernel

theorem outerLeaf257 : SpeziaCore.treeMod 31 [22, 6, -6, 2, -2, -2, 2, -6, 6, -10, -10, 6, -6, 2, -2, -2, 2, -6, 6, -10] outerSuffix = 21 := by
  decide +kernel

theorem outerLeaf258 : SpeziaCore.treeMod 31 [26, -12, -9, -1, 3, -5, -1, 7, 10, 4, -6, -12, -9, -1, 3, -5, -1, 7, 10, 4] outerSuffix = 16 := by
  decide +kernel

theorem outerLeaf259 : SpeziaCore.treeMod 31 [17, -5, -14, 2, 2, -6, 2, 2, 17, -5, -15, -5, -14, 2, 2, -6, 2, 2, 17, -5] outerSuffix = 18 := by
  decide +kernel

theorem outerLeaf260 : SpeziaCore.treeMod 31 [40, -4, -1, -9, 3, 3, -9, -1, -4, 8, 8, -4, -1, -9, 3, 3, -9, -1, -4, 8] outerSuffix = 27 := by
  decide +kernel

theorem outerLeaf261 : SpeziaCore.treeMod 31 [31, 3, -6, -6, 2, 2, -6, -6, 3, -1, -1, 3, -6, -6, 2, 2, -6, -6, 3, -1] outerSuffix = 0 := by
  decide +kernel

theorem outerLeaf262 : SpeziaCore.treeMod 31 [35, -15, -9, -9, 7, -1, -9, 7, 7, 13, 3, -15, -9, -9, 7, -1, -9, 7, 7, 13] outerSuffix = 23 := by
  decide +kernel

theorem outerLeaf263 : SpeziaCore.treeMod 31 [26, -8, -14, -6, 6, -2, -6, 2, 14, 4, -6, -8, -14, -6, 6, -2, -6, 2, 14, 4] outerSuffix = 28 := by
  decide +kernel

theorem outerLeaf264 : SpeziaCore.treeMod 31 [29, 13, 13, -7, -7, 5, 5, -15, -15, 1, -3, 13, 13, -7, -7, 5, 5, -15, -15, 1] outerSuffix = 23 := by
  decide +kernel

theorem outerLeaf265 : SpeziaCore.treeMod 31 [20, 20, 8, -4, -8, 4, 8, -20, -8, -8, -12, 20, 8, -4, -8, 4, 8, -20, -8, -8] outerSuffix = 9 := by
  decide +kernel

theorem outerLeaf266 : SpeziaCore.treeMod 31 [24, 2, 5, -7, -3, 1, 5, -7, -4, 6, -8, 2, 5, -7, -3, 1, 5, -7, -4, 6] outerSuffix = 26 := by
  decide +kernel

theorem outerLeaf267 : SpeziaCore.treeMod 31 [15, 9, 0, -4, -4, 0, 8, -12, 3, -3, -17, 9, 0, -4, -4, 0, 8, -12, 3, -3] outerSuffix = 23 := by
  decide +kernel

theorem outerLeaf268 : SpeziaCore.treeMod 31 [38, 10, 13, -15, -3, 9, -3, -15, -18, 10, 6, 10, 13, -15, -3, 9, -3, -15, -18, 10] outerSuffix = 0 := by
  decide +kernel

theorem outerLeaf269 : SpeziaCore.treeMod 31 [29, 17, 8, -12, -4, 8, 0, -20, -11, 1, -3, 17, 8, -12, -4, 8, 0, -20, -11, 1] outerSuffix = 18 := by
  decide +kernel

theorem outerLeaf270 : SpeziaCore.treeMod 31 [33, -1, 5, -15, 1, 5, -3, -7, -7, 15, 1, -1, 5, -15, 1, 5, -3, -7, -7, 15] outerSuffix = 1 := by
  decide +kernel

theorem outerLeaf271 : SpeziaCore.treeMod 31 [24, 6, 0, -12, 0, 4, 0, -12, 0, 6, -8, 6, 0, -12, 0, 4, 0, -12, 0, 6] outerSuffix = 23 := by
  decide +kernel

end SpeziaOrder41
