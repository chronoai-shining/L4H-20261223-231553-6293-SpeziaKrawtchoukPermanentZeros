import SpeziaOuterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterCell14_00 : SpeziaCore.tree [48, -6, 0, 2, 0, -6, -16, -6, 0, 2, 0, -6] outerTailRows = 44372224 := by decide +kernel

theorem speziaOuterBranch14 : SpeziaCore.tree [48, -6, 0, 2, 0, -6, -16, -6, 0, 2, 0, -6] outerRestRows = 44372224 := speziaOuterCell14_00
