import SpeziaOuterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterCell07_00 : SpeziaCore.tree [39, -3, 3, 1, -1, 5, -25, -3, 3, 1, -1, 5] outerTailRows = 36745472 := by decide +kernel

theorem speziaOuterBranch07 : SpeziaCore.tree [39, -3, 3, 1, -1, 5, -25, -3, 3, 1, -1, 5] outerRestRows = 36745472 := speziaOuterCell07_00
