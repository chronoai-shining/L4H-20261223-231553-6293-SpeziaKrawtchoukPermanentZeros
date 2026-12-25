import SpeziaOrder36Blocks
import CoreBridge
import SpeziaOrder36InnerSum000
import SpeziaOrder36InnerSum001
import SpeziaOrder36InnerSum002
import SpeziaOrder36InnerSum003
import SpeziaOrder36InnerSum004
import SpeziaOrder36InnerSum005
import SpeziaOrder36InnerSum006
import SpeziaOrder36InnerSum007
import SpeziaOrder36InnerSum008
import SpeziaOrder36InnerSum009
import SpeziaOrder36InnerSum010
import SpeziaOrder36InnerSum011
import SpeziaOrder36InnerSum012
import SpeziaOrder36InnerSum013
import SpeziaOrder36InnerSum014
import SpeziaOrder36InnerSum015
import SpeziaOrder36InnerSum016
import SpeziaOrder36InnerSum017
import SpeziaOrder36InnerSum018
import SpeziaOrder36InnerSum019
import SpeziaOrder36InnerSum020
import SpeziaOrder36InnerSum021
import SpeziaOrder36InnerSum022
import SpeziaOrder36InnerSum023
import SpeziaOrder36InnerSum024
import SpeziaOrder36InnerSum025
import SpeziaOrder36InnerSum026
import SpeziaOrder36InnerSum027
import SpeziaOrder36InnerSum028
import SpeziaOrder36InnerSum029
import SpeziaOrder36InnerSum030
import SpeziaOrder36InnerSum031
import SpeziaOrder36InnerSum032
import SpeziaOrder36InnerSum033
import SpeziaOrder36InnerSum034
import SpeziaOrder36InnerSum035
import SpeziaOrder36InnerSum036
import SpeziaOrder36InnerSum037
import SpeziaOrder36InnerSum038
import SpeziaOrder36InnerSum039
import SpeziaOrder36InnerSum040
import SpeziaOrder36InnerSum041
import SpeziaOrder36InnerSum042
import SpeziaOrder36InnerSum043
import SpeziaOrder36InnerSum044
import SpeziaOrder36InnerSum045
import SpeziaOrder36InnerSum046
import SpeziaOrder36InnerSum047
import SpeziaOrder36InnerSum048
import SpeziaOrder36InnerSum049
import SpeziaOrder36InnerSum050
import SpeziaOrder36InnerSum051
import SpeziaOrder36InnerSum052
import SpeziaOrder36InnerSum053
import SpeziaOrder36InnerSum054
import SpeziaOrder36InnerSum055
import SpeziaOrder36InnerSum056
import SpeziaOrder36InnerSum057
import SpeziaOrder36InnerSum058
import SpeziaOrder36InnerSum059
import SpeziaOrder36InnerSum060
import SpeziaOrder36InnerSum061
import SpeziaOrder36InnerSum062
import SpeziaOrder36InnerSum063
import SpeziaOrder36InnerSum064
import SpeziaOrder36InnerSum065
import SpeziaOrder36InnerSum066
import SpeziaOrder36InnerSum067
import SpeziaOrder36InnerSum068
import SpeziaOrder36InnerSum069
import SpeziaOrder36InnerSum070
import SpeziaOrder36InnerSum071
import SpeziaOrder36InnerSum072
import SpeziaOrder36InnerSum073
import SpeziaOrder36InnerSum074
import SpeziaOrder36InnerSum075
import SpeziaOrder36InnerSum076
import SpeziaOrder36InnerSum077
import SpeziaOrder36InnerSum078
import SpeziaOrder36InnerSum079
import SpeziaOrder36InnerSum080
import SpeziaOrder36InnerSum081
import SpeziaOrder36InnerSum082
import SpeziaOrder36InnerSum083
import SpeziaOrder36InnerSum084
import SpeziaOrder36InnerSum085
import SpeziaOrder36InnerSum086
import SpeziaOrder36InnerSum087
import SpeziaOrder36InnerSum088
import SpeziaOrder36InnerSum089
import SpeziaOrder36InnerSum090
import SpeziaOrder36InnerSum091
import SpeziaOrder36InnerSum092
import SpeziaOrder36InnerSum093
import SpeziaOrder36InnerSum094
import SpeziaOrder36InnerSum095
import SpeziaOrder36InnerSum096
import SpeziaOrder36InnerSum097
import SpeziaOrder36InnerSum098
import SpeziaOrder36InnerSum099
import SpeziaOrder36InnerSum100
import SpeziaOrder36InnerSum101
import SpeziaOrder36InnerSum102
import SpeziaOrder36InnerSum103
import SpeziaOrder36InnerSum104
import SpeziaOrder36InnerSum105
import SpeziaOrder36InnerSum106
import SpeziaOrder36InnerSum107
import SpeziaOrder36InnerSum108
import SpeziaOrder36InnerSum109
import SpeziaOrder36InnerSum110
import SpeziaOrder36InnerSum111
import SpeziaOrder36InnerSum112
import SpeziaOrder36InnerSum113
import SpeziaOrder36InnerSum114
import SpeziaOrder36InnerSum115
import SpeziaOrder36InnerSum116
import SpeziaOrder36InnerSum117
import SpeziaOrder36InnerSum118
import SpeziaOrder36InnerSum119
import SpeziaOrder36InnerSum120
import SpeziaOrder36InnerSum121
import SpeziaOrder36InnerSum122
import SpeziaOrder36InnerSum123
import SpeziaOrder36InnerSum124
import SpeziaOrder36InnerSum125
import SpeziaOrder36InnerSum126
import SpeziaOrder36InnerSum127

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder36
open SpeziaOrder36InnerInput

theorem inner_exact : inside.permanent % 11 = 8 := by
  have rows : ((List.finRange 24).map fun i => List.ofFn (inside i)) =
      innerFront ++ innerSuffix := by decide +kernel
  have totals : (innerFront ++ innerSuffix).foldl
      (List.zipWith (· + ·)) (List.replicate 24 (0 : Int)) = [0, 36, 0, 54, 0, -34, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44, 0, 66, 0, -22, 0, -88] := by decide +kernel
  have prefixes : SpeziaCore.prefixTotals [0, 36, 0, 54, 0, -34, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44, 0, 66, 0, -22, 0, -88] innerFront =
      innerTerms000 ++ innerTerms001 ++ innerTerms002 ++ innerTerms003 ++ innerTerms004 ++ innerTerms005 ++ innerTerms006 ++ innerTerms007 ++ innerTerms008 ++ innerTerms009 ++ innerTerms010 ++ innerTerms011 ++ innerTerms012 ++ innerTerms013 ++ innerTerms014 ++ innerTerms015 ++ innerTerms016 ++ innerTerms017 ++ innerTerms018 ++ innerTerms019 ++ innerTerms020 ++ innerTerms021 ++ innerTerms022 ++ innerTerms023 ++ innerTerms024 ++ innerTerms025 ++ innerTerms026 ++ innerTerms027 ++ innerTerms028 ++ innerTerms029 ++ innerTerms030 ++ innerTerms031 ++ innerTerms032 ++ innerTerms033 ++ innerTerms034 ++ innerTerms035 ++ innerTerms036 ++ innerTerms037 ++ innerTerms038 ++ innerTerms039 ++ innerTerms040 ++ innerTerms041 ++ innerTerms042 ++ innerTerms043 ++ innerTerms044 ++ innerTerms045 ++ innerTerms046 ++ innerTerms047 ++ innerTerms048 ++ innerTerms049 ++ innerTerms050 ++ innerTerms051 ++ innerTerms052 ++ innerTerms053 ++ innerTerms054 ++ innerTerms055 ++ innerTerms056 ++ innerTerms057 ++ innerTerms058 ++ innerTerms059 ++ innerTerms060 ++ innerTerms061 ++ innerTerms062 ++ innerTerms063 ++ innerTerms064 ++ innerTerms065 ++ innerTerms066 ++ innerTerms067 ++ innerTerms068 ++ innerTerms069 ++ innerTerms070 ++ innerTerms071 ++ innerTerms072 ++ innerTerms073 ++ innerTerms074 ++ innerTerms075 ++ innerTerms076 ++ innerTerms077 ++ innerTerms078 ++ innerTerms079 ++ innerTerms080 ++ innerTerms081 ++ innerTerms082 ++ innerTerms083 ++ innerTerms084 ++ innerTerms085 ++ innerTerms086 ++ innerTerms087 ++ innerTerms088 ++ innerTerms089 ++ innerTerms090 ++ innerTerms091 ++ innerTerms092 ++ innerTerms093 ++ innerTerms094 ++ innerTerms095 ++ innerTerms096 ++ innerTerms097 ++ innerTerms098 ++ innerTerms099 ++ innerTerms100 ++ innerTerms101 ++ innerTerms102 ++ innerTerms103 ++ innerTerms104 ++ innerTerms105 ++ innerTerms106 ++ innerTerms107 ++ innerTerms108 ++ innerTerms109 ++ innerTerms110 ++ innerTerms111 ++ innerTerms112 ++ innerTerms113 ++ innerTerms114 ++ innerTerms115 ++ innerTerms116 ++ innerTerms117 ++ innerTerms118 ++ innerTerms119 ++ innerTerms120 ++ innerTerms121 ++ innerTerms122 ++ innerTerms123 ++ innerTerms124 ++ innerTerms125 ++ innerTerms126 ++ innerTerms127 := by decide +kernel
  rw [← ryserEval_correct]
  simp only [ryserEval]
  rw [rows, totals, ← SpeziaCore.tree_eq_ryser, SpeziaCore.tree_split, SpeziaCore.terms_mod, prefixes]
  simp only [List.map_append, List.sum_append, innerTerms000_sum, innerTerms001_sum, innerTerms002_sum, innerTerms003_sum, innerTerms004_sum, innerTerms005_sum, innerTerms006_sum, innerTerms007_sum, innerTerms008_sum, innerTerms009_sum, innerTerms010_sum, innerTerms011_sum, innerTerms012_sum, innerTerms013_sum, innerTerms014_sum, innerTerms015_sum, innerTerms016_sum, innerTerms017_sum, innerTerms018_sum, innerTerms019_sum, innerTerms020_sum, innerTerms021_sum, innerTerms022_sum, innerTerms023_sum, innerTerms024_sum, innerTerms025_sum, innerTerms026_sum, innerTerms027_sum, innerTerms028_sum, innerTerms029_sum, innerTerms030_sum, innerTerms031_sum, innerTerms032_sum, innerTerms033_sum, innerTerms034_sum, innerTerms035_sum, innerTerms036_sum, innerTerms037_sum, innerTerms038_sum, innerTerms039_sum, innerTerms040_sum, innerTerms041_sum, innerTerms042_sum, innerTerms043_sum, innerTerms044_sum, innerTerms045_sum, innerTerms046_sum, innerTerms047_sum, innerTerms048_sum, innerTerms049_sum, innerTerms050_sum, innerTerms051_sum, innerTerms052_sum, innerTerms053_sum, innerTerms054_sum, innerTerms055_sum, innerTerms056_sum, innerTerms057_sum, innerTerms058_sum, innerTerms059_sum, innerTerms060_sum, innerTerms061_sum, innerTerms062_sum, innerTerms063_sum, innerTerms064_sum, innerTerms065_sum, innerTerms066_sum, innerTerms067_sum, innerTerms068_sum, innerTerms069_sum, innerTerms070_sum, innerTerms071_sum, innerTerms072_sum, innerTerms073_sum, innerTerms074_sum, innerTerms075_sum, innerTerms076_sum, innerTerms077_sum, innerTerms078_sum, innerTerms079_sum, innerTerms080_sum, innerTerms081_sum, innerTerms082_sum, innerTerms083_sum, innerTerms084_sum, innerTerms085_sum, innerTerms086_sum, innerTerms087_sum, innerTerms088_sum, innerTerms089_sum, innerTerms090_sum, innerTerms091_sum, innerTerms092_sum, innerTerms093_sum, innerTerms094_sum, innerTerms095_sum, innerTerms096_sum, innerTerms097_sum, innerTerms098_sum, innerTerms099_sum, innerTerms100_sum, innerTerms101_sum, innerTerms102_sum, innerTerms103_sum, innerTerms104_sum, innerTerms105_sum, innerTerms106_sum, innerTerms107_sum, innerTerms108_sum, innerTerms109_sum, innerTerms110_sum, innerTerms111_sum, innerTerms112_sum, innerTerms113_sum, innerTerms114_sum, innerTerms115_sum, innerTerms116_sum, innerTerms117_sum, innerTerms118_sum, innerTerms119_sum, innerTerms120_sum, innerTerms121_sum, innerTerms122_sum, innerTerms123_sum, innerTerms124_sum, innerTerms125_sum, innerTerms126_sum, innerTerms127_sum]; decide +kernel

end SpeziaOrder36
