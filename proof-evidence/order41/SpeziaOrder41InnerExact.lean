import SpeziaOrder41Blocks
import CoreBridge
import SpeziaOrder41InnerSum000
import SpeziaOrder41InnerSum001
import SpeziaOrder41InnerSum002
import SpeziaOrder41InnerSum003
import SpeziaOrder41InnerSum004
import SpeziaOrder41InnerSum005
import SpeziaOrder41InnerSum006
import SpeziaOrder41InnerSum007
import SpeziaOrder41InnerSum008
import SpeziaOrder41InnerSum009
import SpeziaOrder41InnerSum010
import SpeziaOrder41InnerSum011
import SpeziaOrder41InnerSum012
import SpeziaOrder41InnerSum013
import SpeziaOrder41InnerSum014
import SpeziaOrder41InnerSum015
import SpeziaOrder41InnerSum016
import SpeziaOrder41InnerSum017
import SpeziaOrder41InnerSum018
import SpeziaOrder41InnerSum019
import SpeziaOrder41InnerSum020
import SpeziaOrder41InnerSum021
import SpeziaOrder41InnerSum022
import SpeziaOrder41InnerSum023
import SpeziaOrder41InnerSum024
import SpeziaOrder41InnerSum025
import SpeziaOrder41InnerSum026
import SpeziaOrder41InnerSum027
import SpeziaOrder41InnerSum028
import SpeziaOrder41InnerSum029
import SpeziaOrder41InnerSum030
import SpeziaOrder41InnerSum031

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder41
open SpeziaOrder41InnerInput

theorem inner_exact : inside.permanent % 31 = 14 := by
  have rows : ((List.finRange 21).map fun i => List.ofFn (inside i)) =
      innerFront ++ innerSuffix := by decide +kernel
  have totals : (innerFront ++ innerSuffix).foldl
      (List.zipWith (· + ·)) (List.replicate 21 (0 : Int)) = [1, 0, -38, 0, 126, 0, 14, 0, -25, 0, -2, 0, 19, 0, 30, 0, -18, 0, -34, 0, 21] := by decide +kernel
  have prefixes : SpeziaCore.prefixTotals [1, 0, -38, 0, 126, 0, 14, 0, -25, 0, -2, 0, 19, 0, 30, 0, -18, 0, -34, 0, 21] innerFront =
      innerTerms000 ++ innerTerms001 ++ innerTerms002 ++ innerTerms003 ++ innerTerms004 ++ innerTerms005 ++ innerTerms006 ++ innerTerms007 ++ innerTerms008 ++ innerTerms009 ++ innerTerms010 ++ innerTerms011 ++ innerTerms012 ++ innerTerms013 ++ innerTerms014 ++ innerTerms015 ++ innerTerms016 ++ innerTerms017 ++ innerTerms018 ++ innerTerms019 ++ innerTerms020 ++ innerTerms021 ++ innerTerms022 ++ innerTerms023 ++ innerTerms024 ++ innerTerms025 ++ innerTerms026 ++ innerTerms027 ++ innerTerms028 ++ innerTerms029 ++ innerTerms030 ++ innerTerms031 := by decide +kernel
  rw [← ryserEval_correct]
  simp only [ryserEval]
  rw [rows, totals, ← SpeziaCore.tree_eq_ryser, SpeziaCore.tree_split, SpeziaCore.terms_mod, prefixes]
  simp only [List.map_append, List.sum_append, innerTerms000_sum, innerTerms001_sum, innerTerms002_sum, innerTerms003_sum, innerTerms004_sum, innerTerms005_sum, innerTerms006_sum, innerTerms007_sum, innerTerms008_sum, innerTerms009_sum, innerTerms010_sum, innerTerms011_sum, innerTerms012_sum, innerTerms013_sum, innerTerms014_sum, innerTerms015_sum, innerTerms016_sum, innerTerms017_sum, innerTerms018_sum, innerTerms019_sum, innerTerms020_sum, innerTerms021_sum, innerTerms022_sum, innerTerms023_sum, innerTerms024_sum, innerTerms025_sum, innerTerms026_sum, innerTerms027_sum, innerTerms028_sum, innerTerms029_sum, innerTerms030_sum, innerTerms031_sum]; decide +kernel

end SpeziaOrder41

