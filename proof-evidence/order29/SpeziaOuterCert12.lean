import SpeziaOuterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterCell12_00 : SpeziaCore.tree [58, -4, -2, 0, 2, 4, -6, -4, -2, 0, 2, 4] outerTailRows = 124810496 := by decide +kernel

theorem speziaOuterBranch12 : SpeziaCore.tree [58, -4, -2, 0, 2, 4, -6, -4, -2, 0, 2, 4] outerRestRows = 124810496 := speziaOuterCell12_00
