import SpeziaOuterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterCell02_00 : SpeziaCore.tree [54, -2, 2, 2, -2, -10, -10, -2, 2, 2, -2, -10] outerTailRows = -13430528 := by decide +kernel

theorem speziaOuterBranch02 : SpeziaCore.tree [54, -2, 2, 2, -2, -10, -10, -2, 2, 2, -2, -10] outerRestRows = -13430528 := speziaOuterCell02_00
