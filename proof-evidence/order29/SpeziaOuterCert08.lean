import SpeziaOuterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem speziaOuterCell08_00 : SpeziaCore.tree [63, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1] outerTailRows = -42356480 := by decide +kernel

theorem speziaOuterBranch08 : SpeziaCore.tree [63, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1] outerRestRows = -42356480 := speziaOuterCell08_00
