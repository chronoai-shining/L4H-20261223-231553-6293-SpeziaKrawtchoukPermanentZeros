import Target
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring

private def coefficientTerm (i a b k : ℕ) : ℤ :=
  (-1 : ℤ) ^ k * (a.choose k : ℤ) * (b.choose (i - k) : ℤ)

private theorem matrix_sum (n : ℕ) (i j : Fin n) :
    speziaMatrix n i j = ∑ k ∈ Finset.range (i.val + 1),
      coefficientTerm i.val j.val (n - 1 - j.val) k := by
  unfold speziaMatrix
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_range] at hk ⊢
    exact lt_of_lt_of_le hk (Nat.succ_le_succ (min_le_left _ _))
  · intro k hk hsmall
    simp only [Finset.mem_range] at hk hsmall
    have hj : j.val < k := by omega
    simp [Nat.choose_eq_zero_of_lt hj]

private theorem reflected_term (i a b k : ℕ) (hk : k ≤ i) :
    coefficientTerm i b a (i-k) = (-1 : ℤ)^i * coefficientTerm i a b k := by
  have hi : i = (i-k) + k := by omega
  have hs : (-1 : ℤ)^i * (-1 : ℤ)^k = (-1 : ℤ)^(i-k) := by
    calc
      (-1 : ℤ)^i * (-1 : ℤ)^k = (-1 : ℤ)^((i-k)+k) * (-1 : ℤ)^k := by
        exact congrArg (fun x : ℕ => (-1 : ℤ)^x * (-1 : ℤ)^k) hi
      _ = (-1 : ℤ)^(i-k) * ((-1 : ℤ)^2)^k := by rw [pow_add, ← pow_mul]; ring
      _ = (-1 : ℤ)^(i-k) := by simp
  simp only [coefficientTerm, show i-(i-k)=k by omega, ← hs]
  ring

theorem reverse_column (n : ℕ) (i j : Fin n) :
    speziaMatrix n i j.rev = (-1 : ℤ)^i.val * speziaMatrix n i j := by
  rw [matrix_sum, matrix_sum]
  have hr : j.rev.val = n - 1 - j.val := by rw [Fin.val_rev]; omega
  have hrr : n - 1 - j.rev.val = j.val := by rw [hr]; have := j.isLt; omega
  rw [hrr, hr, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k => coefficientTerm i.val (n-1-j.val) j.val k) (i.val+1)]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  simpa using reflected_term i.val j.val (n-1-j.val) k (by omega)

theorem triangular_parity (n : ℕ) :
    ((∑ i ∈ Finset.range n, i) % 2 = 1) ↔ n % 4 = 2 ∨ n % 4 = 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_mod]
      omega
