import Target
import TriangularPermanent
import Mathlib.Data.ZMod.Basic

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder37

def reorderMap : Fin 16 ⊕ Fin 21 → Fin 37
  | .inl i => ([0, 1, 2, 3, 4, 5, 6, 7, 29, 30, 31, 32, 33, 34, 35, 36] : List (Fin 37))[i.val]?.getD 0
  | .inr i => ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List (Fin 37))[i.val]?.getD 0

def inverseReorder (i : Fin 37) : Fin 16 ⊕ Fin 21 :=
  ([Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6, Sum.inr 7, Sum.inr 8, Sum.inr 9, Sum.inr 10, Sum.inr 11, Sum.inr 12, Sum.inr 13, Sum.inr 14, Sum.inr 15, Sum.inr 16, Sum.inr 17, Sum.inr 18, Sum.inr 19, Sum.inr 20, Sum.inl 8, Sum.inl 9, Sum.inl 10, Sum.inl 11, Sum.inl 12, Sum.inl 13, Sum.inl 14, Sum.inl 15] : List (Fin 16 ⊕ Fin 21))[i.val]?.getD (.inl 0)

def reorder : Fin 16 ⊕ Fin 21 ≃ Fin 37 where
  toFun := reorderMap
  invFun := inverseReorder
  left_inv := by
    show ∀ i : Fin 16 ⊕ Fin 21, inverseReorder (reorderMap i) = i
    decide +kernel
  right_inv := by
    show ∀ i : Fin 37, reorderMap (inverseReorder i) = i
    decide +kernel

def rho : ℤ →+* ZMod 29 := Int.castRingHom (ZMod 29)

def reduced : Matrix (Fin 37) (Fin 37) (ZMod 29) := (speziaMatrix 37).map rho

def fromRows {n : ℕ} (rows : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => ((rows[i.val]?).getD [])[j.val]?.getD 0

def outerRows : List (List ℤ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [7, 5, 3, 1, -1, -3, -5, -7, 7, 5, 3, 1, -1, -3, -5, -7],
  [-8, 9, 1, -3, -3, 1, 9, -8, -8, 9, 1, -3, -3, 1, 9, -8],
  [6, 5, -5, -3, 3, 5, -5, -6, 6, 5, -5, -3, 3, 5, -5, -6],
  [6, -5, -5, 3, 3, -5, -5, 6, 6, -5, -5, 3, 3, -5, -5, 6],
  [-8, -9, 1, 3, -3, -1, 9, 8, -8, -9, 1, 3, -3, -1, 9, 8],
  [7, -5, 3, -1, -1, 3, -5, 7, 7, -5, 3, -1, -1, 3, -5, 7],
  [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1],
  [1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1],
  [7, 5, 3, 1, -1, -3, -5, -7, -7, -5, -3, -1, 1, 3, 5, 7],
  [-8, 9, 1, -3, -3, 1, 9, -8, 8, -9, -1, 3, 3, -1, -9, 8],
  [6, 5, -5, -3, 3, 5, -5, -6, -6, -5, 5, 3, -3, -5, 5, 6],
  [6, -5, -5, 3, 3, -5, -5, 6, -6, 5, 5, -3, -3, 5, 5, -6],
  [-8, -9, 1, 3, -3, -1, 9, 8, 8, 9, -1, -3, 3, 1, -9, -8],
  [7, -5, 3, -1, -1, 3, -5, 7, -7, 5, -3, 1, 1, -3, 5, -7],
  [1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1]]
def innerRows : List (List ℤ) := [[-5, 13, 7, -13, -10, 3, 7, -14, 1, -11, -14, -11, 1, -14, 7, 3, -10, -13, 7, 13, -5],
  [5, -3, 6, 12, 6, 13, 3, 10, -6, 4, 0, -4, 6, -10, -3, -13, -6, -12, -6, 3, -5],
  [-5, -7, -10, 1, 12, -7, 6, -7, -11, -9, -13, -9, -11, -7, 6, -7, 12, 1, -10, -7, -5],
  [5, -12, 5, 14, 1, -4, -3, -2, -13, 7, 0, -7, 13, 2, 3, 4, -1, -14, -5, 12, -5],
  [-5, 2, 9, -10, 4, 7, 14, -10, 5, 11, 4, 11, 5, -10, 14, 7, 4, -10, 9, 2, -5],
  [5, 8, -3, -2, 4, -7, 1, -3, 2, -14, 0, 14, -2, 3, -1, 7, -4, 2, 3, -8, -5],
  [-5, 11, 6, 11, 9, 12, -11, -9, -8, 4, -11, 4, -8, -9, -11, 12, 9, 11, 6, 11, -5],
  [5, -1, 11, -6, 3, 11, 10, 1, -11, -7, 0, 7, 11, -1, -10, -11, -3, 6, -11, 1, -5],
  [-5, -9, 10, 5, 8, -6, 2, -9, 1, -10, -3, -10, 1, -9, 2, -6, 8, 5, 10, -9, -5],
  [5, -10, -11, 3, -10, -12, -8, -1, 7, -13, 0, 13, -7, 1, 8, 12, 10, -3, 11, 10, -5],
  [-5, 0, -8, 0, 7, 0, -9, 0, -6, 0, 13, 0, -6, 0, -9, 0, 7, 0, -8, 0, -5],
  [5, 10, -11, -3, -10, 12, -8, 1, 7, 13, 0, -13, -7, -1, 8, -12, 10, 3, 11, -10, -5],
  [-5, 9, 10, -5, 8, 6, 2, 9, 1, 10, -3, 10, 1, 9, 2, 6, 8, -5, 10, 9, -5],
  [5, 1, 11, 6, 3, -11, 10, -1, -11, 7, 0, -7, 11, 1, -10, 11, -3, -6, -11, -1, -5],
  [-5, -11, 6, -11, 9, -12, -11, 9, -8, -4, -11, -4, -8, 9, -11, -12, 9, -11, 6, -11, -5],
  [5, -8, -3, 2, 4, 7, 1, 3, 2, 14, 0, -14, -2, -3, -1, -7, -4, -2, 3, 8, -5],
  [-5, -2, 9, 10, 4, -7, 14, 10, 5, -11, 4, -11, 5, 10, 14, -7, 4, 10, 9, -2, -5],
  [5, 12, 5, -14, 1, 4, -3, 2, -13, -7, 0, 7, 13, -2, 3, -4, -1, 14, -5, -12, -5],
  [-5, 7, -10, -1, 12, 7, 6, 7, -11, 9, -13, 9, -11, 7, 6, 7, 12, -1, -10, 7, -5],
  [5, 3, 6, -12, 6, -13, 3, -10, -6, -4, 0, 4, 6, 10, -3, 13, -6, 12, -6, -3, -5],
  [-5, -13, 7, 13, -10, -3, 7, 14, 1, 11, -14, 11, 1, 14, 7, -3, -10, 13, 7, -13, -5]]
def outside : Matrix (Fin 16) (Fin 16) ℤ := fromRows outerRows
def inside : Matrix (Fin 21) (Fin 21) ℤ := fromRows innerRows

theorem lower_left_zero :
    ∀ i : Fin 21, ∀ j : Fin 16, reduced (reorder (.inr i)) (reorder (.inl j)) = 0 := by
  decide +kernel

theorem check_outer :
    ∀ i j : Fin 16, rho (outside i j) = reduced (reorder (.inl i)) (reorder (.inl j)) := by
  decide +kernel

theorem check_inner :
    ∀ i j : Fin 21, rho (inside i j) = reduced (reorder (.inr i)) (reorder (.inr j)) := by
  decide +kernel

def topRight : Matrix (Fin 16) (Fin 21) (ZMod 29) :=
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
    rho (speziaMatrix 37).permanent = rho outside.permanent * rho inside.permanent := by
  rw [← Matrix.permanent_map_ring]
  change reduced.permanent = _
  rw [← Matrix.permanent_reindex_equiv reorder reduced, block_form,
    Matrix.permanent_fromBlocks_zero₂₁, Matrix.permanent_map_ring, Matrix.permanent_map_ring]

end SpeziaOrder37
