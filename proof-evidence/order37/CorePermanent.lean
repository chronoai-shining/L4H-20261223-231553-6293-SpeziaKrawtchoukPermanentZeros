import Std

namespace SpeziaCore

def tree (totals : List Int) : List (List Int) → Int
  | [] => totals.prod
  | row :: rows => tree totals rows - tree (List.zipWith (· - ·) totals row) rows

def prefixTotals (totals : List Int) : List (List Int) → List (Int × List Int)
  | [] => [(1, totals)]
  | row :: rows =>
    prefixTotals totals rows ++
      (prefixTotals (List.zipWith (· - ·) totals row) rows).map fun p => (-p.1, p.2)

private theorem sum_negmap (terms : List (Int × List Int)) (f : List Int → Int) :
    (terms.map (fun p => -p.1 * f p.2)).sum = -(terms.map (fun p => p.1 * f p.2)).sum := by
  induction terms with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Int.neg_mul]
    omega

theorem tree_split (totals : List Int) (front suffix : List (List Int)) :
    tree totals (front ++ suffix) =
      ((prefixTotals totals front).map fun p => p.1 * tree p.2 suffix).sum := by
  induction front generalizing totals with
  | nil => simp [prefixTotals]
  | cons row rows ih =>
    simp only [List.cons_append, tree, prefixTotals, List.map_append, List.map_map,
      List.sum_append, Function.comp_def, ih]
    rw [sum_negmap _ (fun x => tree x suffix)]
    omega

end SpeziaCore
