import SpeziaOuterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterCell15_00 : SpeziaCore.tree [38, -4, 2, 0, -2, 4, -26, -4, 2, 0, -2, 4] outerTailRows = 457984 := by decide +kernel

theorem speziaOuterBranch15 : SpeziaCore.tree [38, -4, 2, 0, -2, 4, -26, -4, 2, 0, -2, 4] outerRestRows = 457984 := speziaOuterCell15_00
