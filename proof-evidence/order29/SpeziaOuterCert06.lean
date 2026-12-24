import SpeziaOuterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterCell06_00 : SpeziaCore.tree [49, -5, 1, 3, 1, -5, -15, -5, 1, 3, 1, -5] outerTailRows = -8170240 := by decide +kernel

theorem speziaOuterBranch06 : SpeziaCore.tree [49, -5, 1, 3, 1, -5, -15, -5, 1, 3, 1, -5] outerRestRows = -8170240 := speziaOuterCell06_00
