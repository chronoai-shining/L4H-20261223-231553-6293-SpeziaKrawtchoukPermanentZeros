import SpeziaOuterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterCell03_00 : SpeziaCore.tree [44, 0, 4, 0, -4, 0, -20, 0, 4, 0, -4, 0] outerTailRows = -66996992 := by decide +kernel

theorem speziaOuterBranch03 : SpeziaCore.tree [44, 0, 4, 0, -4, 0, -20, 0, 4, 0, -4, 0] outerRestRows = -66996992 := speziaOuterCell03_00
