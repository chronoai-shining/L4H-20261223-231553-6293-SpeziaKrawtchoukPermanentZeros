import SpeziaOuterCert00
import SpeziaOuterCert01
import SpeziaOuterCert02
import SpeziaOuterCert03
import SpeziaOuterCert04
import SpeziaOuterCert05
import SpeziaOuterCert06
import SpeziaOuterCert07
import SpeziaOuterCert08
import SpeziaOuterCert09
import SpeziaOuterCert10
import SpeziaOuterCert11
import SpeziaOuterCert12
import SpeziaOuterCert13
import SpeziaOuterCert14
import SpeziaOuterCert15

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterTreeValue : SpeziaCore.tree [64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ([[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [5, 3, 1, -1, -3, -5, 5, 3, 1, -1, -3, -5], [10, 2, -2, -2, 2, 10, 10, 2, -2, -2, 2, 10], [10, -2, -2, 2, 2, -10, 10, -2, -2, 2, 2, -10]] ++ outerRestRows) = 149176320 := by
  rw [SpeziaCore.tree_split]
  change (List.sum [
      (1 : Int) * SpeziaCore.tree [64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] outerRestRows,
      (-1 : Int) * SpeziaCore.tree [54, 2, 2, -2, -2, 10, -10, 2, 2, -2, -2, 10] outerRestRows,
      (-1 : Int) * SpeziaCore.tree [54, -2, 2, 2, -2, -10, -10, -2, 2, 2, -2, -10] outerRestRows,
      (1 : Int) * SpeziaCore.tree [44, 0, 4, 0, -4, 0, -20, 0, 4, 0, -4, 0] outerRestRows,
      (-1 : Int) * SpeziaCore.tree [59, -3, -1, 1, 3, 5, -5, -3, -1, 1, 3, 5] outerRestRows,
      (1 : Int) * SpeziaCore.tree [49, -1, 1, -1, 1, 15, -15, -1, 1, -1, 1, 15] outerRestRows,
      (1 : Int) * SpeziaCore.tree [49, -5, 1, 3, 1, -5, -15, -5, 1, 3, 1, -5] outerRestRows,
      (-1 : Int) * SpeziaCore.tree [39, -3, 3, 1, -1, 5, -25, -3, 3, 1, -1, 5] outerRestRows,
      (-1 : Int) * SpeziaCore.tree [63, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1] outerRestRows,
      (1 : Int) * SpeziaCore.tree [53, 1, 1, -3, -3, 9, -11, 1, 1, -3, -3, 9] outerRestRows,
      (1 : Int) * SpeziaCore.tree [53, -3, 1, 1, -3, -11, -11, -3, 1, 1, -3, -11] outerRestRows,
      (-1 : Int) * SpeziaCore.tree [43, -1, 3, -1, -5, -1, -21, -1, 3, -1, -5, -1] outerRestRows,
      (1 : Int) * SpeziaCore.tree [58, -4, -2, 0, 2, 4, -6, -4, -2, 0, 2, 4] outerRestRows,
      (-1 : Int) * SpeziaCore.tree [48, -2, 0, -2, 0, 14, -16, -2, 0, -2, 0, 14] outerRestRows,
      (-1 : Int) * SpeziaCore.tree [48, -6, 0, 2, 0, -6, -16, -6, 0, 2, 0, -6] outerRestRows,
      (1 : Int) * SpeziaCore.tree [38, -4, 2, 0, -2, 4, -26, -4, 2, 0, -2, 4] outerRestRows]) = 149176320
  simp only [speziaOuterBranch00, speziaOuterBranch01, speziaOuterBranch02, speziaOuterBranch03, speziaOuterBranch04, speziaOuterBranch05, speziaOuterBranch06, speziaOuterBranch07, speziaOuterBranch08, speziaOuterBranch09, speziaOuterBranch10, speziaOuterBranch11, speziaOuterBranch12, speziaOuterBranch13, speziaOuterBranch14, speziaOuterBranch15]
  decide +kernel
