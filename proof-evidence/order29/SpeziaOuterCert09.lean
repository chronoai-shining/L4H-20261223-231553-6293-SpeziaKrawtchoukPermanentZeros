import SpeziaOuterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterCell09_00 : SpeziaCore.tree [53, 1, 1, -3, -3, 9, -11, 1, 1, -3, -3, 9] outerTailRows = 65983744 := by decide +kernel

theorem speziaOuterBranch09 : SpeziaCore.tree [53, 1, 1, -3, -3, 9, -11, 1, 1, -3, -3, 9] outerRestRows = 65983744 := speziaOuterCell09_00
