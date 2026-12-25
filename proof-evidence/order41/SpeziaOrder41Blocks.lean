import Target
import TriangularPermanent
import Mathlib.Data.ZMod.Basic

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder41

def reorderMap : Fin 20 ⊕ Fin 21 → Fin 41
  | .inl i => ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List (Fin 41))[i.val]?.getD 0
  | .inr i => ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List (Fin 41))[i.val]?.getD 0

def inverseReorder (i : Fin 41) : Fin 20 ⊕ Fin 21 :=
  ([Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inl 8, Sum.inl 9, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6, Sum.inr 7, Sum.inr 8, Sum.inr 9, Sum.inr 10, Sum.inr 11, Sum.inr 12, Sum.inr 13, Sum.inr 14, Sum.inr 15, Sum.inr 16, Sum.inr 17, Sum.inr 18, Sum.inr 19, Sum.inr 20, Sum.inl 10, Sum.inl 11, Sum.inl 12, Sum.inl 13, Sum.inl 14, Sum.inl 15, Sum.inl 16, Sum.inl 17, Sum.inl 18, Sum.inl 19] : List (Fin 20 ⊕ Fin 21))[i.val]?.getD (.inl 0)

def reorder : Fin 20 ⊕ Fin 21 ≃ Fin 41 where
  toFun := reorderMap
  invFun := inverseReorder
  left_inv := by
    show ∀ i : Fin 20 ⊕ Fin 21, inverseReorder (reorderMap i) = i
    decide +kernel
  right_inv := by
    show ∀ i : Fin 41, reorderMap (inverseReorder i) = i
    decide +kernel

def rho : ℤ →+* ZMod 31 := Int.castRingHom (ZMod 31)

def reduced : Matrix (Fin 41) (Fin 41) (ZMod 31) := (speziaMatrix 41).map rho

def fromRows {n : ℕ} (rows : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => ((rows[i.val]?).getD [])[j.val]?.getD 0

def outerRows : List (List ℤ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [9, 7, 5, 3, 1, -1, -3, -5, -7, -9, 9, 7, 5, 3, 1, -1, -3, -5, -7, -9],
  [5, -11, 8, 0, -4, -4, 0, 8, -11, 5, 5, -11, 8, 0, -4, -4, 0, 8, -11, 5],
  [-9, -3, 0, -8, -4, 4, 8, 0, 3, 9, -9, -3, 0, -8, -4, 4, 8, 0, 3, 9],
  [2, 14, -14, -6, 6, 6, -6, -14, 14, 2, 2, 14, -14, -6, 6, 6, -6, -14, 14, 2],
  [2, -14, -14, 6, 6, -6, -6, 14, 14, -2, 2, -14, -14, 6, 6, -6, -6, 14, 14, -2],
  [-9, 3, 0, 8, -4, -4, 8, 0, 3, -9, -9, 3, 0, 8, -4, -4, 8, 0, 3, -9],
  [5, 11, 8, 0, -4, 4, 0, -8, -11, -5, 5, 11, 8, 0, -4, 4, 0, -8, -11, -5],
  [9, -7, 5, -3, 1, 1, -3, 5, -7, 9, 9, -7, 5, -3, 1, 1, -3, 5, -7, 9],
  [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1],
  [9, 7, 5, 3, 1, -1, -3, -5, -7, -9, -9, -7, -5, -3, -1, 1, 3, 5, 7, 9],
  [5, -11, 8, 0, -4, -4, 0, 8, -11, 5, -5, 11, -8, 0, 4, 4, 0, -8, 11, -5],
  [-9, -3, 0, -8, -4, 4, 8, 0, 3, 9, 9, 3, 0, 8, 4, -4, -8, 0, -3, -9],
  [2, 14, -14, -6, 6, 6, -6, -14, 14, 2, -2, -14, 14, 6, -6, -6, 6, 14, -14, -2],
  [2, -14, -14, 6, 6, -6, -6, 14, 14, -2, -2, 14, 14, -6, -6, 6, 6, -14, -14, 2],
  [-9, 3, 0, 8, -4, -4, 8, 0, 3, -9, 9, -3, 0, -8, 4, 4, -8, 0, -3, 9],
  [5, 11, 8, 0, -4, 4, 0, -8, -11, -5, -5, -11, -8, 0, 4, -4, 0, 8, 11, 5],
  [9, -7, 5, -3, 1, 1, -3, 5, -7, 9, -9, 7, -5, 3, -1, -1, 3, -5, 7, -9],
  [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]]
def innerRows : List (List ℤ) := [[1, 11, 4, 7, 9, -4, 10, 11, -14, -2, -4, -2, -14, 11, 10, -4, 9, 7, 4, 11, 1],
  [-1, -13, 3, -8, 7, 2, -4, 6, 9, -6, 0, 6, -9, -6, 4, -2, -7, 8, -3, 13, 1],
  [1, 15, -6, -1, 0, -9, -7, -9, 7, 4, 10, 4, 7, -9, -7, -9, 0, -1, -6, 15, 1],
  [-1, 14, 5, 12, 13, -9, 7, -8, -6, 14, 0, -14, 6, 8, -7, 9, -13, -12, -5, -14, 1],
  [1, -12, 0, 14, -11, -15, -13, -12, 2, -6, 11, -6, 2, -12, -13, -15, -11, 14, 0, -12, 1],
  [-1, 10, -9, 8, 5, 0, -3, -9, 1, 5, 0, -5, -1, 9, 3, 0, -5, -8, 9, -10, 1],
  [1, -8, -9, -8, 10, 5, 8, -11, -3, -9, -14, -9, -3, -11, 8, 5, 10, -8, -9, -8, 1],
  [-1, 6, -8, 9, 7, -8, 10, 13, -4, 8, 0, -8, 4, -13, -10, 8, -7, -9, 8, -6, 1],
  [1, -4, -2, -3, 12, 13, 11, -12, 10, 6, -2, 6, 10, -12, 11, 13, 12, -3, -2, -4, 1],
  [-1, 2, 8, 13, 4, 10, -14, -13, -11, 4, 0, -4, 11, 13, 14, -10, -4, -13, -8, -2, 1],
  [1, 0, -10, 0, 14, 0, 4, 0, -7, 0, -4, 0, -7, 0, 4, 0, 14, 0, -10, 0, 1],
  [-1, -2, 8, -13, 4, -10, -14, 13, -11, -4, 0, 4, 11, -13, 14, 10, -4, 13, -8, 2, 1],
  [1, 4, -2, 3, 12, -13, 11, 12, 10, -6, -2, -6, 10, 12, 11, -13, 12, 3, -2, 4, 1],
  [-1, -6, -8, -9, 7, 8, 10, -13, -4, -8, 0, 8, 4, 13, -10, -8, -7, 9, 8, 6, 1],
  [1, 8, -9, 8, 10, -5, 8, 11, -3, 9, -14, 9, -3, 11, 8, -5, 10, 8, -9, 8, 1],
  [-1, -10, -9, -8, 5, 0, -3, 9, 1, -5, 0, 5, -1, -9, 3, 0, -5, 8, 9, 10, 1],
  [1, 12, 0, -14, -11, 15, -13, 12, 2, 6, 11, 6, 2, 12, -13, 15, -11, -14, 0, 12, 1],
  [-1, -14, 5, -12, 13, 9, 7, 8, -6, -14, 0, 14, 6, -8, -7, -9, -13, 12, -5, 14, 1],
  [1, -15, -6, 1, 0, 9, -7, 9, 7, -4, 10, -4, 7, 9, -7, 9, 0, 1, -6, -15, 1],
  [-1, 13, 3, 8, 7, -2, -4, -6, 9, 6, 0, -6, -9, 6, 4, 2, -7, -8, -3, -13, 1],
  [1, -11, 4, -7, 9, 4, 10, -11, -14, 2, -4, 2, -14, -11, 10, 4, 9, -7, 4, -11, 1]]
def outside : Matrix (Fin 20) (Fin 20) ℤ := fromRows outerRows
def inside : Matrix (Fin 21) (Fin 21) ℤ := fromRows innerRows

theorem lower_left_zero :
    ∀ i : Fin 21, ∀ j : Fin 20, reduced (reorder (.inr i)) (reorder (.inl j)) = 0 := by
  decide +kernel

theorem check_outer :
    ∀ i j : Fin 20, rho (outside i j) = reduced (reorder (.inl i)) (reorder (.inl j)) := by
  decide +kernel

theorem check_inner :
    ∀ i j : Fin 21, rho (inside i j) = reduced (reorder (.inr i)) (reorder (.inr j)) := by
  decide +kernel

def topRight : Matrix (Fin 20) (Fin 21) (ZMod 31) :=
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
    rho (speziaMatrix 41).permanent = rho outside.permanent * rho inside.permanent := by
  rw [← Matrix.permanent_map_ring]
  change reduced.permanent = _
  rw [← Matrix.permanent_reindex_equiv reorder reduced, block_form,
    Matrix.permanent_fromBlocks_zero₂₁, Matrix.permanent_map_ring, Matrix.permanent_map_ring]

end SpeziaOrder41

