import SpeziaOuterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterCell13_00 : SpeziaCore.tree [48, -2, 0, -2, 0, 14, -16, -2, 0, -2, 0, 14] outerTailRows = 7819520 := by decide +kernel

theorem speziaOuterBranch13 : SpeziaCore.tree [48, -2, 0, -2, 0, 14, -16, -2, 0, -2, 0, 14] outerRestRows = 7819520 := speziaOuterCell13_00
