import SpeziaOuterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterCell00_00 : SpeziaCore.tree [64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] outerTailRows = -3851008 := by decide +kernel

theorem speziaOuterBranch00 : SpeziaCore.tree [64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] outerRestRows = -3851008 := speziaOuterCell00_00
