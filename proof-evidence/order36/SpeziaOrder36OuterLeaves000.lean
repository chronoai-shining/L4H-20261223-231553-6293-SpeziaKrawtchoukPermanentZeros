import SpeziaOrder36OuterInput

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder36
open SpeziaOrder36OuterInput

theorem outerLeaf0 : SpeziaCore.treeMod 11 [10, 0, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0] outerSuffix = 4 := by
  decide +kernel

theorem outerLeaf1 : SpeziaCore.treeMod 11 [9, -1, 21, -1, -1, -1, -1, -1, -1, -1, -1, -1] outerSuffix = 0 := by
  decide +kernel

end SpeziaOrder36
