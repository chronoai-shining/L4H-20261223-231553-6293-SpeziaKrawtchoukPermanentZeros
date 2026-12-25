import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Finset Equiv
open Equiv.Perm

namespace Matrix

variable {α β R : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] [CommSemiring R]

set_option backward.isDefEq.respectTransparency false in
theorem permanent_fromBlocks_zero₂₁ (A : Matrix α α R) (B : Matrix α β R) (D : Matrix β β R) :
    (Matrix.fromBlocks A B 0 D).permanent = A.permanent * D.permanent := by
  classical
  simp_rw [permanent]
  convert Eq.symm <|
    sum_subset (M := R)
      (subset_univ ((sumCongrHom α β).range : Set (Perm (α ⊕ β))).toFinset) ?_
  · simp_rw [sum_mul_sum, ← sum_product', univ_product_univ]
    refine sum_nbij (fun σ ↦ σ.fst.sumCongr σ.snd) ?_ ?_ ?_ ?_
    · intro σ _
      simp
    · intro σ _ τ _
      dsimp only
      intro h
      have he : ∀ x, Perm.sumCongr σ.fst σ.snd x = Perm.sumCongr τ.fst τ.snd x :=
        DFunLike.congr_fun h
      simp only [Sum.map_inr, Sum.map_inl, Perm.sumCongr_apply, Sum.forall, Sum.inl.injEq,
        Sum.inr.injEq] at he
      ext x
      · exact he.left x
      · exact he.right x
    · intro σ hσ
      rw [mem_coe, Set.mem_toFinset] at hσ
      obtain ⟨τ, hτ⟩ := hσ
      use τ
      rw [← hτ]
      simp
    · simp only [forall_prop_of_true, Prod.forall, mem_univ]
      intro σ τ
      rw [Fintype.prod_sum_type]
      simp_rw [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, fromBlocks_apply₁₁,
        fromBlocks_apply₂₂]
  · intro σ _ hσ
    have hn : ¬∀ x, ∃ y, Sum.inl y = σ (Sum.inl x) := by
      rw [Set.mem_toFinset] at hσ
      simpa only [Set.MapsTo, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff] using
        mt mem_sumCongrHom_range_of_perm_mapsTo_inl hσ
    obtain ⟨a, ha⟩ := not_forall.mp hn
    rcases hx : σ (Sum.inl a) with a₂ | b
    · exact absurd hx.symm ((not_exists.mp ha) a₂)
    · rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inl a))]
      rw [hx, fromBlocks_apply₂₁, zero_apply]

theorem permanent_reindex_equiv (e : α ≃ β) (M : Matrix β β R) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold permanent
  apply Fintype.sum_equiv (Equiv.permCongr e)
  intro σ
  apply Fintype.prod_equiv e
  intro i
  simp [submatrix]

theorem permanent_map_ring {S : Type*} [CommSemiring S] (f : R →+* S) (M : Matrix α α R) :
    (M.map f).permanent = f M.permanent := by
  simp [permanent, map_sum, map_prod, Matrix.map_apply]

end Matrix
