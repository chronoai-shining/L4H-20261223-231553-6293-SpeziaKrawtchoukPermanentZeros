import SpeziaOrder37Blocks
import CoreBridge
import SpeziaOrder37OuterSum000
import SpeziaOrder37OuterSum001

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder37
open SpeziaOrder37OuterInput

theorem outer_exact : outside.permanent = 1038080130924544 := by
  have rows : ((List.finRange 16).map fun i => List.ofFn (outside i)) =
      outerFront ++ outerSuffix := by decide +kernel
  have totals : (outerFront ++ outerSuffix).foldl
      (List.zipWith (· + ·)) (List.replicate 16 (0 : Int)) = [24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  have prefixes : SpeziaCore.prefixTotals [24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] outerFront =
      outerTerms000 ++ outerTerms001 := by decide +kernel
  rw [← ryserEval_correct]
  simp only [ryserEval]
  rw [rows, totals, ← SpeziaCore.tree_eq_ryser, SpeziaCore.tree_split, prefixes]
  simp only [List.map_append, List.sum_append, outerTerms000_sum, outerTerms001_sum]; decide +kernel

end SpeziaOrder37
