import SpeziaOuterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterCell05_00 : SpeziaCore.tree [49, -1, 1, -1, 1, 15, -15, -1, 1, -1, 1, 15] outerTailRows = -79799040 := by decide +kernel

theorem speziaOuterBranch05 : SpeziaCore.tree [49, -1, 1, -1, 1, 15, -15, -1, 1, -1, 1, 15] outerRestRows = -79799040 := speziaOuterCell05_00
