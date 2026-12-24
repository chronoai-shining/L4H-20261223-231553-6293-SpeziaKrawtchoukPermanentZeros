import SpeziaOuterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterCell11_00 : SpeziaCore.tree [43, -1, 3, -1, -5, -1, -21, -1, 3, -1, -5, -1] outerTailRows = -97914624 := by decide +kernel

theorem speziaOuterBranch11 : SpeziaCore.tree [43, -1, 3, -1, -5, -1, -21, -1, 3, -1, -5, -1] outerRestRows = -97914624 := speziaOuterCell11_00
