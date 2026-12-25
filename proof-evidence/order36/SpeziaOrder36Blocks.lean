import Target
import TriangularPermanent
import Mathlib.Data.ZMod.Basic

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder36

def reorderMap : Fin 12 ⊕ Fin 24 → Fin 36
  | .inl i => ([0, 1, 2, 11, 12, 13, 22, 23, 24, 33, 34, 35] : List (Fin 36))[i.val]?.getD 0
  | .inr i => ([3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 30, 31, 32] : List (Fin 36))[i.val]?.getD 0

def inverseReorder (i : Fin 36) : Fin 12 ⊕ Fin 24 :=
  ([Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6, Sum.inr 7, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 8, Sum.inr 9, Sum.inr 10, Sum.inr 11, Sum.inr 12, Sum.inr 13, Sum.inr 14, Sum.inr 15, Sum.inl 6, Sum.inl 7, Sum.inl 8, Sum.inr 16, Sum.inr 17, Sum.inr 18, Sum.inr 19, Sum.inr 20, Sum.inr 21, Sum.inr 22, Sum.inr 23, Sum.inl 9, Sum.inl 10, Sum.inl 11] : List (Fin 12 ⊕ Fin 24))[i.val]?.getD (.inl 0)

def reorder : Fin 12 ⊕ Fin 24 ≃ Fin 36 where
  toFun := reorderMap
  invFun := inverseReorder
  left_inv := by
    show ∀ i : Fin 12 ⊕ Fin 24, inverseReorder (reorderMap i) = i
    decide +kernel
  right_inv := by
    show ∀ i : Fin 36, reorderMap (inverseReorder i) = i
    decide +kernel

def rho : ℤ →+* ZMod 11 := Int.castRingHom (ZMod 11)

def reduced : Matrix (Fin 36) (Fin 36) (ZMod 11) := (speziaMatrix 36).map rho

def fromRows {n : ℕ} (rows : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => ((rows[i.val]?).getD [])[j.val]?.getD 0

def outerRows : List (List ℤ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [2, 0, -2, 2, 0, -2, 2, 0, -2, 2, 0, -2],
  [1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1],
  [3, 3, 3, 1, 1, 1, -1, -1, -1, -3, -3, -3],
  [-5, 0, 5, 2, 0, -2, -2, 0, 2, 5, 0, -5],
  [3, -3, 3, 1, -1, 1, -1, 1, -1, -3, 3, -3],
  [3, 3, 3, -1, -1, -1, -1, -1, -1, 3, 3, 3],
  [-5, 0, 5, -2, 0, 2, -2, 0, 2, -5, 0, 5],
  [3, -3, 3, -1, 1, -1, -1, 1, -1, 3, -3, 3],
  [1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1],
  [2, 0, -2, -2, 0, 2, 2, 0, -2, -2, 0, 2],
  [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1]]
def innerRows : List (List ℤ) := [[3, 1, -3, 5, -5, 3, -1, -3, 3, 1, -3, 5, -5, 3, -1, -3, 3, 1, -3, 5, -5, 3, -1, -3],
  [-3, 4, -5, 4, 4, -5, 4, -3, -3, 4, -5, 4, 4, -5, 4, -3, -3, 4, -5, 4, 4, -5, 4, -3],
  [3, 2, 3, 4, -4, -3, -2, -3, 3, 2, 3, 4, -4, -3, -2, -3, 3, 2, 3, 4, -4, -3, -2, -3],
  [-3, 3, -2, 2, 2, -2, 3, -3, -3, 3, -2, 2, 2, -2, 3, -3, -3, 3, -2, 2, 2, -2, 3, -3],
  [3, 3, 2, 2, -2, -2, -3, -3, 3, 3, 2, 2, -2, -2, -3, -3, 3, 3, 2, 2, -2, -2, -3, -3],
  [-3, 2, -3, 4, 4, -3, 2, -3, -3, 2, -3, 4, 4, -3, 2, -3, -3, 2, -3, 4, 4, -3, 2, -3],
  [3, 4, 5, 4, -4, -5, -4, -3, 3, 4, 5, 4, -4, -5, -4, -3, 3, 4, 5, 4, -4, -5, -4, -3],
  [-3, 1, 3, 5, 5, 3, 1, -3, -3, 1, 3, 5, 5, 3, 1, -3, -3, 1, 3, 5, 5, 3, 1, -3],
  [-5, 2, 5, -1, 1, -5, -2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 5, -2, -5, 1, -1, 5, 2, -5],
  [5, -3, 1, -3, -3, 1, -3, 5, 0, 0, 0, 0, 0, 0, 0, 0, -5, 3, -1, 3, 3, -1, 3, -5],
  [-5, 4, -5, -3, 3, 5, -4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 5, -4, 5, 3, -3, -5, 4, -5],
  [5, -5, -4, 4, 4, -4, -5, 5, 0, 0, 0, 0, 0, 0, 0, 0, -5, 5, 4, -4, -4, 4, 5, -5],
  [-5, -5, 4, 4, -4, -4, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, -4, -4, 4, 4, -5, -5],
  [5, 4, 5, -3, -3, 5, 4, 5, 0, 0, 0, 0, 0, 0, 0, 0, -5, -4, -5, 3, 3, -5, -4, -5],
  [-5, -3, -1, -3, 3, 1, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 5, 3, 1, 3, -3, -1, -3, -5],
  [5, 2, -5, -1, -1, -5, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0, -5, -2, 5, 1, 1, 5, -2, -5],
  [3, 1, -3, 5, -5, 3, -1, -3, -3, -1, 3, -5, 5, -3, 1, 3, 3, 1, -3, 5, -5, 3, -1, -3],
  [-3, 4, -5, 4, 4, -5, 4, -3, 3, -4, 5, -4, -4, 5, -4, 3, -3, 4, -5, 4, 4, -5, 4, -3],
  [3, 2, 3, 4, -4, -3, -2, -3, -3, -2, -3, -4, 4, 3, 2, 3, 3, 2, 3, 4, -4, -3, -2, -3],
  [-3, 3, -2, 2, 2, -2, 3, -3, 3, -3, 2, -2, -2, 2, -3, 3, -3, 3, -2, 2, 2, -2, 3, -3],
  [3, 3, 2, 2, -2, -2, -3, -3, -3, -3, -2, -2, 2, 2, 3, 3, 3, 3, 2, 2, -2, -2, -3, -3],
  [-3, 2, -3, 4, 4, -3, 2, -3, 3, -2, 3, -4, -4, 3, -2, 3, -3, 2, -3, 4, 4, -3, 2, -3],
  [3, 4, 5, 4, -4, -5, -4, -3, -3, -4, -5, -4, 4, 5, 4, 3, 3, 4, 5, 4, -4, -5, -4, -3],
  [-3, 1, 3, 5, 5, 3, 1, -3, 3, -1, -3, -5, -5, -3, -1, 3, -3, 1, 3, 5, 5, 3, 1, -3]]
def outside : Matrix (Fin 12) (Fin 12) ℤ := fromRows outerRows
def inside : Matrix (Fin 24) (Fin 24) ℤ := fromRows innerRows

theorem lower_left_zero :
    ∀ i : Fin 24, ∀ j : Fin 12, reduced (reorder (.inr i)) (reorder (.inl j)) = 0 := by
  decide +kernel

theorem check_outer :
    ∀ i j : Fin 12, rho (outside i j) = reduced (reorder (.inl i)) (reorder (.inl j)) := by
  decide +kernel

theorem check_inner :
    ∀ i j : Fin 24, rho (inside i j) = reduced (reorder (.inr i)) (reorder (.inr j)) := by
  decide +kernel

def topRight : Matrix (Fin 12) (Fin 24) (ZMod 11) :=
  fun i j => reduced (reorder (.inl i)) (reorder (.inr j))

theorem block_form : reduced.submatrix reorder reorder =
    Matrix.fromBlocks (outside.map rho) topRight 0 (inside.map rho) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · exact (check_outer i j).symm
  · rfl
  · exact lower_left_zero i j
  · exact (check_inner i j).symm

theorem permanent_mod_factor :
    rho (speziaMatrix 36).permanent = rho outside.permanent * rho inside.permanent := by
  rw [← Matrix.permanent_map_ring]
  change reduced.permanent = _
  rw [← Matrix.permanent_reindex_equiv reorder reduced, block_form,
    Matrix.permanent_fromBlocks_zero₂₁, Matrix.permanent_map_ring, Matrix.permanent_map_ring]

end SpeziaOrder36
