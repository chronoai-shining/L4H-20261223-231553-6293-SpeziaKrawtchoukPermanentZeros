import Target
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Lattice

open scoped BigOperators

private def misses {n : ℕ} (i : Fin n) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun f => ∀ c, f c ≠ i

private def weight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (f : Fin n → Fin n) : ℤ :=
  ∏ j, A (f j) j

private theorem misses_intersection {n : ℕ} (S : Finset (Fin n)) (f : Fin n → Fin n) :
    f ∈ S.inf misses ↔ ∀ j, f j ∉ S := by
  simp only [Finset.mem_inf, misses, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h j hj
    exact h (f j) hj j rfl
  · intro h i hi j he
    exact h j (he.symm ▸ hi)

private theorem filter_product {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) :
    (∑ f ∈ S.inf misses, weight A f) = ∏ j, ∑ i ∈ Sᶜ, A i j := by
  classical
  calc
    (∑ f ∈ S.inf misses, weight A f) = ∑ f, if ∀ j, f j ∉ S then weight A f else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext f
      simp [misses_intersection]
    _ = ∑ f : Fin n → Fin n, ∏ j, if f j ∉ S then A (f j) j else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      split
      next h => simp [weight, h]
      next h =>
        push Not at h
        obtain ⟨j, hj⟩ := h
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right (by simpa using hj))
    _ = ∏ j : Fin n, ∑ i : Fin n, if i ∉ S then A i j else 0 :=
      (Fintype.prod_sum (fun (j : Fin n) (i : Fin n) => if i ∉ S then A i j else 0)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp

private theorem perm_part {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    A.permanent = ∑ f ∈ (Finset.univ : Finset (Fin n)).inf (fun i => (misses i)ᶜ), weight A f := by
  classical
  unfold Matrix.permanent
  refine Finset.sum_bij (fun σ _ => ⇑σ) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [Finset.mem_inf, Finset.mem_univ, Finset.mem_compl, misses, Finset.mem_filter,
      true_and, forall_const, not_forall, not_not]
    exact σ.surjective
  · intro σ _ τ _ h
    exact Equiv.ext (congrFun h)
  · intro f hf
    simp only [Finset.mem_inf, Finset.mem_univ, Finset.mem_compl, misses, Finset.mem_filter,
      true_and, forall_const, not_forall, not_not] at hf
    exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf, hf⟩,
      Finset.mem_univ _, rfl⟩
  · intro σ _
    rfl

theorem spezia_permanent_ryser {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    A.permanent = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      (-1 : ℤ) ^ S.card * ∏ j, ∑ i ∈ Sᶜ, A i j := by
  classical
  rw [perm_part, Finset.inclusion_exclusion_sum_inf_compl Finset.univ misses (weight A)]
  apply Finset.sum_congr rfl
  intro S _
  rw [filter_product]
  simp
