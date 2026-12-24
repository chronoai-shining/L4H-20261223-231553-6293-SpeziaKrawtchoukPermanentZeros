import SpeziaReflection
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.GroupTheory.Perm.Basic

namespace SpeziaTensor

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

def tensor {m n : ℕ} (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) R :=
  fun i j => A i.1 j.1 * B i.2 j.2

theorem tensor_permanent_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
    (reflection : ∀ i j : Fin m, A i j.rev = (-1 : R)^i.val * A i j)
    (mParity : m % 4 = 2 ∨ m % 4 = 3) (nParity : n % 2 = 1) (two : (2 : R) ≠ 0) :
    (tensor A B).permanent = 0 := by
  let τ : Equiv.Perm (Fin m × Fin n) := Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))
  let M := tensor A B
  have invariant : (M.submatrix id τ).permanent = M.permanent :=
    Matrix.permanent_permute_rows τ M
  have hpar : ((∑ i : Fin m × Fin n, i.1.val) % 2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    change (n * (∑ i : Fin m, i.val)) % 2 = 1
    have hs : (∑ i : Fin m, i.val) = ∑ i ∈ Finset.range m, i :=
      Fin.sum_univ_eq_sum_range (fun t : ℕ => t) m
    rw [hs, Nat.mul_mod, nParity, (triangular_parity m).mpr mParity]
  have signed : (M.submatrix id τ).permanent = -M.permanent := by
    simp only [Matrix.permanent, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    have inside (i : Fin m × Fin n) :
        (M.submatrix id τ) (σ i) i = (-1 : R)^(σ i).1.val * M (σ i) i := by
      change (A (σ i).1 i.1.rev * B (σ i).2 i.2) =
        (-1 : R)^(σ i).1.val * (A (σ i).1 i.1 * B (σ i).2 i.2)
      rw [reflection, mul_assoc]
    simp only [inside, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hs : (∑ i : Fin m × Fin n, (σ i).1.val) = ∑ i : Fin m × Fin n, i.1.val :=
      Equiv.sum_comp σ (fun i => i.1.val)
    rw [hs, neg_one_pow_eq_pow_mod_two, hpar, pow_one, neg_one_mul]
  have hself : M.permanent = -M.permanent := invariant.symm.trans signed
  have zero : (2 : R) * M.permanent = 0 := by
    rw [two_mul]
    calc
      M.permanent + M.permanent = M.permanent + (-M.permanent) :=
        congrArg (fun t => M.permanent + t) hself
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp zero).resolve_left two

theorem krawtchouk_tensor_permanent_zero {m n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (mParity : m % 4 = 2 ∨ m % 4 = 3)
    (nParity : n % 2 = 1) (two : (2 : R) ≠ 0) :
    (tensor ((speziaMatrix m).map (Int.castRingHom R)) B).permanent = 0 := by
  apply tensor_permanent_zero _ _ _ mParity nParity two
  intro i j
  simp only [Matrix.map_apply]
  rw [reverse_column, map_mul, map_pow, map_neg, map_one]

end SpeziaTensor
