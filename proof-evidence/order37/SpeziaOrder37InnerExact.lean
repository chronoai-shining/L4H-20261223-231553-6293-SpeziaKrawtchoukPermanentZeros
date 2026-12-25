import SpeziaOrder37Blocks
import CoreBridge
import SpeziaOrder37InnerSum000
import SpeziaOrder37InnerSum001
import SpeziaOrder37InnerSum002
import SpeziaOrder37InnerSum003
import SpeziaOrder37InnerSum004
import SpeziaOrder37InnerSum005
import SpeziaOrder37InnerSum006
import SpeziaOrder37InnerSum007
import SpeziaOrder37InnerSum008
import SpeziaOrder37InnerSum009
import SpeziaOrder37InnerSum010
import SpeziaOrder37InnerSum011
import SpeziaOrder37InnerSum012
import SpeziaOrder37InnerSum013
import SpeziaOrder37InnerSum014
import SpeziaOrder37InnerSum015
import SpeziaOrder37InnerSum016
import SpeziaOrder37InnerSum017
import SpeziaOrder37InnerSum018
import SpeziaOrder37InnerSum019
import SpeziaOrder37InnerSum020
import SpeziaOrder37InnerSum021
import SpeziaOrder37InnerSum022
import SpeziaOrder37InnerSum023
import SpeziaOrder37InnerSum024
import SpeziaOrder37InnerSum025
import SpeziaOrder37InnerSum026
import SpeziaOrder37InnerSum027
import SpeziaOrder37InnerSum028
import SpeziaOrder37InnerSum029
import SpeziaOrder37InnerSum030
import SpeziaOrder37InnerSum031

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder37
open SpeziaOrder37InnerInput

theorem inner_exact : inside.permanent = 6017722822184507192905472000 := by
  have rows : ((List.finRange 21).map fun i => List.ofFn (inside i)) =
      innerFront ++ innerSuffix := by decide +kernel
  have totals : (innerFront ++ innerSuffix).foldl
      (List.zipWith (· + ·)) (List.replicate 21 (0 : Int)) = [-5, 0, 52, 0, 61, 0, 33, 0, -72, 0, -61, 0, 12, 0, 21, 0, 45, 0, 20, 0, -105] := by decide +kernel
  have prefixes : SpeziaCore.prefixTotals [-5, 0, 52, 0, 61, 0, 33, 0, -72, 0, -61, 0, 12, 0, 21, 0, 45, 0, 20, 0, -105] innerFront =
      innerTerms000 ++ innerTerms001 ++ innerTerms002 ++ innerTerms003 ++ innerTerms004 ++ innerTerms005 ++ innerTerms006 ++ innerTerms007 ++ innerTerms008 ++ innerTerms009 ++ innerTerms010 ++ innerTerms011 ++ innerTerms012 ++ innerTerms013 ++ innerTerms014 ++ innerTerms015 ++ innerTerms016 ++ innerTerms017 ++ innerTerms018 ++ innerTerms019 ++ innerTerms020 ++ innerTerms021 ++ innerTerms022 ++ innerTerms023 ++ innerTerms024 ++ innerTerms025 ++ innerTerms026 ++ innerTerms027 ++ innerTerms028 ++ innerTerms029 ++ innerTerms030 ++ innerTerms031 := by decide +kernel
  rw [← ryserEval_correct]
  simp only [ryserEval]
  rw [rows, totals, ← SpeziaCore.tree_eq_ryser, SpeziaCore.tree_split, prefixes]
  simp only [List.map_append, List.sum_append, innerTerms000_sum, innerTerms001_sum, innerTerms002_sum, innerTerms003_sum, innerTerms004_sum, innerTerms005_sum, innerTerms006_sum, innerTerms007_sum, innerTerms008_sum, innerTerms009_sum, innerTerms010_sum, innerTerms011_sum, innerTerms012_sum, innerTerms013_sum, innerTerms014_sum, innerTerms015_sum, innerTerms016_sum, innerTerms017_sum, innerTerms018_sum, innerTerms019_sum, innerTerms020_sum, innerTerms021_sum, innerTerms022_sum, innerTerms023_sum, innerTerms024_sum, innerTerms025_sum, innerTerms026_sum, innerTerms027_sum, innerTerms028_sum, innerTerms029_sum, innerTerms030_sum, innerTerms031_sum]; decide +kernel

end SpeziaOrder37
