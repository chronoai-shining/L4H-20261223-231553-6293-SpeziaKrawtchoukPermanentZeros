import SpeziaOuterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterCell04_00 : SpeziaCore.tree [59, -3, -1, 1, 3, 5, -5, -3, -1, 1, 3, 5] outerTailRows = 83357952 := by decide +kernel

theorem speziaOuterBranch04 : SpeziaCore.tree [59, -3, -1, 1, 3, 5, -5, -3, -1, 1, 3, 5] outerRestRows = 83357952 := speziaOuterCell04_00
