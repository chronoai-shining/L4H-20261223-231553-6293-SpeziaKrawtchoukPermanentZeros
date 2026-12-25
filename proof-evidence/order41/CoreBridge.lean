import CorePermanent
import RyserEval

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem SpeziaCore.tree_eq_ryser (totals : List Int) (rows : List (List Int)) :
    SpeziaCore.tree totals rows = ryserTree totals rows := by
  induction rows generalizing totals with
  | nil => rfl
  | cons h t ih => simp only [SpeziaCore.tree, ryserTree, ih]
