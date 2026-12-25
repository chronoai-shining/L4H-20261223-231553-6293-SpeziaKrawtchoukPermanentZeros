import SpeziaOrder41OuterInput

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder41
open SpeziaOrder41OuterInput

theorem outerLeaf160 : SpeziaCore.treeMod 31 [32, -4, -5, 5, 3, -3, -5, 5, 4, 0, 0, -4, -5, 5, 3, -3, -5, 5, 4, 0] outerSuffix = 3 := by
  decide +kernel

theorem outerLeaf161 : SpeziaCore.treeMod 31 [23, 3, -10, 8, 2, -4, -2, 0, 11, -9, -9, 3, -10, 8, 2, -4, -2, 0, 11, -9] outerSuffix = 9 := by
  decide +kernel

theorem outerLeaf162 : SpeziaCore.treeMod 31 [27, -15, -13, 5, 7, -7, -5, 13, 15, 5, -5, -15, -13, 5, 7, -7, -5, 13, 15, 5] outerSuffix = 2 := by
  decide +kernel

theorem outerLeaf163 : SpeziaCore.treeMod 31 [18, -8, -18, 8, 6, -8, -2, 8, 22, -4, -14, -8, -18, 8, 6, -8, -2, 8, 22, -4] outerSuffix = 19 := by
  decide +kernel

theorem outerLeaf164 : SpeziaCore.treeMod 31 [41, -7, -5, -3, 7, 1, -13, 5, 1, 9, 9, -7, -5, -3, 7, 1, -13, 5, 1, 9] outerSuffix = 8 := by
  decide +kernel

theorem outerLeaf165 : SpeziaCore.treeMod 31 [32, 0, -10, 0, 6, 0, -10, 0, 8, 0, 0, 0, -10, 0, 6, 0, -10, 0, 8, 0] outerSuffix = 5 := by
  decide +kernel

theorem outerLeaf166 : SpeziaCore.treeMod 31 [36, -18, -13, -3, 11, -3, -13, 13, 12, 14, 4, -18, -13, -3, 11, -3, -13, 13, 12, 14] outerSuffix = 1 := by
  decide +kernel

theorem outerLeaf167 : SpeziaCore.treeMod 31 [27, -11, -18, 0, 10, -4, -10, 8, 19, 5, -5, -11, -18, 0, 10, -4, -10, 8, 19, 5] outerSuffix = 15 := by
  decide +kernel

theorem outerLeaf168 : SpeziaCore.treeMod 31 [30, 10, 9, -1, -3, 3, 1, -9, -10, 2, -2, 10, 9, -1, -3, 3, 1, -9, -10, 2] outerSuffix = 26 := by
  decide +kernel

theorem outerLeaf169 : SpeziaCore.treeMod 31 [21, 17, 4, 2, -4, 2, 4, -14, -3, -7, -11, 17, 4, 2, -4, 2, 4, -14, -3, -7] outerSuffix = 6 := by
  decide +kernel

theorem outerLeaf170 : SpeziaCore.treeMod 31 [25, -1, 1, -1, 1, -1, 1, -1, 1, 7, -7, -1, 1, -1, 1, -1, 1, -1, 1, 7] outerSuffix = 4 := by
  decide +kernel

theorem outerLeaf171 : SpeziaCore.treeMod 31 [16, 6, -4, 2, 0, -2, 4, -6, 8, -2, -16, 6, -4, 2, 0, -2, 4, -6, 8, -2] outerSuffix = 22 := by
  decide +kernel

theorem outerLeaf172 : SpeziaCore.treeMod 31 [39, 7, 9, -9, 1, 7, -7, -9, -13, 11, 7, 7, 9, -9, 1, 7, -7, -9, -13, 11] outerSuffix = 5 := by
  decide +kernel

theorem outerLeaf173 : SpeziaCore.treeMod 31 [30, 14, 4, -6, 0, 6, -4, -14, -6, 2, -2, 14, 4, -6, 0, 6, -4, -14, -6, 2] outerSuffix = 11 := by
  decide +kernel

theorem outerLeaf174 : SpeziaCore.treeMod 31 [34, -4, 1, -9, 5, 3, -7, -1, -2, 16, 2, -4, 1, -9, 5, 3, -7, -1, -2, 16] outerSuffix = 30 := by
  decide +kernel

theorem outerLeaf175 : SpeziaCore.treeMod 31 [25, 3, -4, -6, 4, 2, -4, -6, 5, 7, -7, 3, -4, -6, 4, 2, -4, -6, 5, 7] outerSuffix = 5 := by
  decide +kernel

end SpeziaOrder41
