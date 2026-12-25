import SpeziaOrder36OuterLeaves000

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder36
open SpeziaOrder36OuterInput

def outerTerms000 : List (Int × List Int) := [((1 : Int), [10, 0, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0]), ((-1 : Int), [9, -1, 21, -1, -1, -1, -1, -1, -1, -1, -1, -1])]

theorem outerTerms000_sum :
    (outerTerms000.map (fun z => z.1 * SpeziaCore.treeMod 11 z.2 outerSuffix)).sum = 4 := by
  change (List.sum [
    (1 : Int) * SpeziaCore.treeMod 11 [10, 0, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0] outerSuffix, (-1 : Int) * SpeziaCore.treeMod 11 [9, -1, 21, -1, -1, -1, -1, -1, -1, -1, -1, -1] outerSuffix
  ]) = 4
  simp only [outerLeaf0, outerLeaf1]
  decide +kernel

end SpeziaOrder36
