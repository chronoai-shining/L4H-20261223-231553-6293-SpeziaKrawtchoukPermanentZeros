import SpeziaOrder41Blocks
import CoreBridge
import SpeziaOrder41OuterSum000
import SpeziaOrder41OuterSum001
import SpeziaOrder41OuterSum002
import SpeziaOrder41OuterSum003
import SpeziaOrder41OuterSum004
import SpeziaOrder41OuterSum005
import SpeziaOrder41OuterSum006
import SpeziaOrder41OuterSum007
import SpeziaOrder41OuterSum008
import SpeziaOrder41OuterSum009
import SpeziaOrder41OuterSum010
import SpeziaOrder41OuterSum011
import SpeziaOrder41OuterSum012
import SpeziaOrder41OuterSum013
import SpeziaOrder41OuterSum014
import SpeziaOrder41OuterSum015

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder41
open SpeziaOrder41OuterInput

theorem outer_exact : outside.permanent % 31 = 24 := by
  have rows : ((List.finRange 20).map fun i => List.ofFn (outside i)) =
      outerFront ++ outerSuffix := by decide +kernel
  have totals : (outerFront ++ outerSuffix).foldl
      (List.zipWith (· + ·)) (List.replicate 20 (0 : Int)) = [32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  have prefixes : SpeziaCore.prefixTotals [32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] outerFront =
      outerTerms000 ++ outerTerms001 ++ outerTerms002 ++ outerTerms003 ++ outerTerms004 ++ outerTerms005 ++ outerTerms006 ++ outerTerms007 ++ outerTerms008 ++ outerTerms009 ++ outerTerms010 ++ outerTerms011 ++ outerTerms012 ++ outerTerms013 ++ outerTerms014 ++ outerTerms015 := by decide +kernel
  rw [← ryserEval_correct]
  simp only [ryserEval]
  rw [rows, totals, ← SpeziaCore.tree_eq_ryser, SpeziaCore.tree_split, SpeziaCore.terms_mod, prefixes]
  simp only [List.map_append, List.sum_append, outerTerms000_sum, outerTerms001_sum, outerTerms002_sum, outerTerms003_sum, outerTerms004_sum, outerTerms005_sum, outerTerms006_sum, outerTerms007_sum, outerTerms008_sum, outerTerms009_sum, outerTerms010_sum, outerTerms011_sum, outerTerms012_sum, outerTerms013_sum, outerTerms014_sum, outerTerms015_sum]; decide +kernel

end SpeziaOrder41

