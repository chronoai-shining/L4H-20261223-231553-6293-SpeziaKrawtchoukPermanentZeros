import SpeziaOuterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterCell01_00 : SpeziaCore.tree [54, 2, 2, -2, -2, 10, -10, 2, 2, -2, -2, 10] outerTailRows = -58928896 := by decide +kernel

theorem speziaOuterBranch01 : SpeziaCore.tree [54, 2, 2, -2, -2, 10, -10, 2, 2, -2, -2, 10] outerRestRows = -58928896 := speziaOuterCell01_00
