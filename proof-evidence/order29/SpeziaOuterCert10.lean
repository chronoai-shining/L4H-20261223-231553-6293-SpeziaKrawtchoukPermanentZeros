import SpeziaOuterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterCell10_00 : SpeziaCore.tree [53, -3, 1, 1, -3, -11, -11, -3, 1, 1, -3, -11] outerTailRows = 76406016 := by decide +kernel

theorem speziaOuterBranch10 : SpeziaCore.tree [53, -3, 1, 1, -3, -11, -11, -3, 1, 1, -3, -11] outerRestRows = 76406016 := speziaOuterCell10_00
