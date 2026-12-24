import SpeziaMod29
import RyserEval
import SpeziaOuterTotal
import SpeziaMiddleTotal

namespace SpeziaMod29

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem core_tree_ryser (totals : List Int) (rows : List (List Int)) :
    SpeziaCore.tree totals rows = ryserTree totals rows := by
  induction rows generalizing totals with
  | nil => rfl
  | cons h t ih => simp only [SpeziaCore.tree, ryserTree, ih]

theorem outside_exact : outside.permanent = 149176320 := by
  have rows : ((List.finRange 12).map fun i => List.ofFn (outside i)) =
      [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [5, 3, 1, -1, -3, -5, 5, 3, 1, -1, -3, -5], [10, 2, -2, -2, 2, 10, 10, 2, -2, -2, 2, 10], [10, -2, -2, 2, 2, -10, 10, -2, -2, 2, 2, -10]] ++ outerRestRows := by decide +kernel
  have totals : ([[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [5, 3, 1, -1, -3, -5, 5, 3, 1, -1, -3, -5], [10, 2, -2, -2, 2, 10, 10, 2, -2, -2, 2, 10], [10, -2, -2, 2, 2, -10, 10, -2, -2, 2, 2, -10]] ++ outerRestRows).foldl
      (List.zipWith (· + ·)) (List.replicate 12 (0 : Int)) = [64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    decide +kernel
  rw [← ryserEval_correct]
  simp only [ryserEval]
  rw [rows, totals, ← core_tree_ryser]
  exact speziaOuterTreeValue

theorem inside_exact : inside.permanent = 50018263281203200 := by
  have rows : ((List.finRange 17).map fun i => List.ofFn (inside i)) =
      [[-5, 11, -2, -6, 8, -10, 3, -1, 4, -1, 3, -10, 8, -6, -2, 11, -5], [5, -1, -10, -2, -4, -2, 5, 3, 0, -3, -5, 2, 4, 2, 10, 1, -5], [-5, -9, 2, -9, -3, 3, 0, -8, -11, -8, 0, 3, -3, -9, 2, -9, -5], [5, -4, 3, 10, -1, -1, -4, 4, 0, -4, 4, 1, 1, -10, -3, 4, -5]] ++ middleRestRows := by decide +kernel
  have totals : ([[-5, 11, -2, -6, 8, -10, 3, -1, 4, -1, 3, -10, 8, -6, -2, 11, -5], [5, -1, -10, -2, -4, -2, 5, 3, 0, -3, -5, 2, 4, 2, 10, 1, -5], [-5, -9, 2, -9, -3, 3, 0, -8, -11, -8, 0, 3, -3, -9, 2, -9, -5], [5, -4, 3, 10, -1, -1, -4, 4, 0, -4, 4, 1, 1, -10, -3, 4, -5]] ++ middleRestRows).foldl
      (List.zipWith (· + ·)) (List.replicate 17 (0 : Int)) = [-5, 0, -36, 0, 14, 0, 36, 0, -41, 0, 4, 0, 18, 0, 4, 0, -85] := by
    decide +kernel
  rw [← ryserEval_correct]
  simp only [ryserEval]
  rw [rows, totals, ← core_tree_ryser]
  exact speziaMiddleTreeValue

theorem residue29 : rho (speziaMatrix 29).permanent = 4 := by
  rw [permanent_mod_factor, outside_exact, inside_exact]
  decide +kernel

theorem order29_nonzero : (speziaMatrix 29).permanent ≠ 0 := by
  intro h
  have impossible := residue29
  rw [h, map_zero] at impossible
  exact (by decide : (0 : ZMod 23) ≠ 4) impossible

end SpeziaMod29
