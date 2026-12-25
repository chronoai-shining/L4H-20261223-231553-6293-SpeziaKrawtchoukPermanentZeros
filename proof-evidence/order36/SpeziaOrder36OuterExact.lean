import SpeziaOrder36Blocks
import CoreBridge
import SpeziaOrder36OuterSum000

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder36
open SpeziaOrder36OuterInput

theorem outer_exact : outside.permanent % 11 = 4 := by
  have rows : ((List.finRange 12).map fun i => List.ofFn (outside i)) =
      outerFront ++ outerSuffix := by decide +kernel
  have totals : (outerFront ++ outerSuffix).foldl
      (List.zipWith (· + ·)) (List.replicate 12 (0 : Int)) = [10, 0, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  have prefixes : SpeziaCore.prefixTotals [10, 0, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0] outerFront =
      outerTerms000 := by decide +kernel
  rw [← ryserEval_correct]
  simp only [ryserEval]
  rw [rows, totals, ← SpeziaCore.tree_eq_ryser, SpeziaCore.tree_split, SpeziaCore.terms_mod, prefixes]
  rw [outerTerms000_sum]; decide +kernel

end SpeziaOrder36
