import Ryser
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

open scoped BigOperators

/-- Exclude or retain each row. The totals initially contain every row. -/
def ryserTree (totals : List ℤ) : List (List ℤ) → ℤ
  | [] => totals.prod
  | row :: rows => ryserTree totals rows - ryserTree (List.zipWith (· - ·) totals row) rows

private theorem zip_sub_ofFn {n : ℕ} (f g : Fin n → ℤ) :
    List.zipWith (· - ·) (List.ofFn f) (List.ofFn g) = List.ofFn (fun j => f j - g j) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

private theorem ryserTree_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (rows : List (Fin n)) (nd : rows.Nodup) (totals : Fin n → ℤ) :
    ryserTree (List.ofFn totals) (rows.map fun i => List.ofFn (A i)) =
      ∑ S ∈ rows.toFinset.powerset, (-1 : ℤ) ^ S.card *
        ∏ j, (totals j - ∑ i ∈ S, A i j) := by
  induction rows generalizing totals with
  | nil => simp [ryserTree, List.prod_ofFn]
  | cons i rows ih =>
    obtain ⟨notMem, restNodup⟩ := List.nodup_cons.mp nd
    have ni : i ∉ rows.toFinset := by simpa using notMem
    simp only [List.map_cons, ryserTree, zip_sub_ofFn, List.toFinset_cons]
    rw [ih restNodup, ih restNodup, Finset.sum_powerset_insert ni, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro S hS
    have h : i ∉ S := fun hi => ni ((Finset.mem_powerset.mp hS) hi)
    rw [Finset.card_insert_of_notMem h, pow_succ, mul_neg_one, neg_mul]
    congr 2
    apply Finset.prod_congr rfl
    intro j _
    rw [Finset.sum_insert h, sub_sub]

def ryserEval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  let rows := (List.finRange n).map fun i => List.ofFn (A i)
  let totals := rows.foldl (List.zipWith (· + ·)) (List.replicate n 0)
  ryserTree totals rows

private theorem zip_add_ofFn {n : ℕ} (f g : Fin n → ℤ) :
    List.zipWith (· + ·) (List.ofFn f) (List.ofFn g) = List.ofFn (fun j => f j + g j) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

private theorem fold_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (rows : List (Fin n)) (nd : rows.Nodup) (totals : Fin n → ℤ) :
    (rows.map fun i => List.ofFn (A i)).foldl (List.zipWith (· + ·)) (List.ofFn totals) =
      List.ofFn (fun j => totals j + ∑ i ∈ rows.toFinset, A i j) := by
  induction rows generalizing totals with
  | nil => simp
  | cons i rows ih =>
    obtain ⟨notMem, restNodup⟩ := List.nodup_cons.mp nd
    have ni : i ∉ rows.toFinset := by simpa using notMem
    simp only [List.map_cons, List.foldl_cons, zip_add_ofFn, ih restNodup,
      List.toFinset_cons, Finset.sum_insert ni, add_assoc]

theorem ryserEval_correct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ryserEval A = A.permanent := by
  simp only [ryserEval]
  rw [← List.ofFn_const]
  rw [fold_eq_sum A _ (List.nodup_finRange _) (fun _ => 0)]
  simp only [List.toFinset_finRange, zero_add]
  rw [ryserTree_eq_sum A _ (List.nodup_finRange _), List.toFinset_finRange, spezia_permanent_ryser]
  apply Finset.sum_congr rfl
  intro S _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [← Finset.sum_compl_add_sum S (fun i => A i j), add_sub_cancel_right]
