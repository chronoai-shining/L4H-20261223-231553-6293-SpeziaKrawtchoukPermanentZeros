import Target
import TriangularPermanent
import Mathlib.Data.ZMod.Basic

namespace SpeziaMod29

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def reorderMap : Fin 12 ⊕ Fin 17 → Fin 29
  | .inl i => if i.val < 6 then ⟨i.val, by omega⟩ else ⟨i.val + 17, by omega⟩
  | .inr i => ⟨i.val + 6, by omega⟩

def inverseReorder (i : Fin 29) : Fin 12 ⊕ Fin 17 :=
  if h₆ : i.val < 6 then .inl ⟨i.val, by omega⟩
  else if h₂₃ : i.val < 23 then .inr ⟨i.val - 6, by omega⟩
  else .inl ⟨i.val - 17, by omega⟩

def reorder : Fin 12 ⊕ Fin 17 ≃ Fin 29 where
  toFun := reorderMap
  invFun := inverseReorder
  left_inv := by
    show ∀ i : Fin 12 ⊕ Fin 17, inverseReorder (reorderMap i) = i
    decide +kernel
  right_inv := by
    show ∀ i : Fin 29, reorderMap (inverseReorder i) = i
    decide +kernel

def rho : ℤ →+* ZMod 23 := Int.castRingHom (ZMod 23)

def reduced : Matrix (Fin 29) (Fin 29) (ZMod 23) := (speziaMatrix 29).map rho

def fromRows {n : ℕ} (rows : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => ((rows[i.val]?).getD [])[j.val]?.getD 0

def outerRows : List (List ℤ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [5, 3, 1, -1, -3, -5, 5, 3, 1, -1, -3, -5],
  [10, 2, -2, -2, 2, 10, 10, 2, -2, -2, 2, 10],
  [10, -2, -2, 2, 2, -10, 10, -2, -2, 2, 2, -10],
  [5, -3, 1, 1, -3, 5, 5, -3, 1, 1, -3, 5],
  [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1],
  [1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1],
  [5, 3, 1, -1, -3, -5, -5, -3, -1, 1, 3, 5],
  [10, 2, -2, -2, 2, 10, -10, -2, 2, 2, -2, -10],
  [10, -2, -2, 2, 2, -10, -10, 2, 2, -2, -2, 10],
  [5, -3, 1, 1, -3, 5, -5, 3, -1, -1, 3, -5],
  [1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1]
]
def middleRows : List (List ℤ) := [
  [-5, 11, -2, -6, 8, -10, 3, -1, 4, -1, 3, -10, 8, -6, -2, 11, -5],
  [5, -1, -10, -2, -4, -2, 5, 3, 0, -3, -5, 2, 4, 2, 10, 1, -5],
  [-5, -9, 2, -9, -3, 3, 0, -8, -11, -8, 0, 3, -3, -9, 2, -9, -5],
  [5, -4, 3, 10, -1, -1, -4, 4, 0, -4, 4, 1, 1, -10, -3, 4, -5],
  [-5, -6, -5, 5, -4, -2, 3, 3, -1, 3, 3, -2, -4, 5, -5, -6, -5],
  [5, -7, 4, 4, 3, 9, 8, 2, 0, -2, -8, -9, -3, -4, -4, 7, -5],
  [-5, -3, 0, -8, 8, -4, 2, -8, -10, -8, 2, -4, 8, -8, 0, -3, -5],
  [5, -10, -7, 1, 1, -3, -1, 5, 0, -5, 1, 3, -1, -1, 7, 10, -5],
  [-5, 0, -6, 0, -2, 0, 4, 0, -5, 0, 4, 0, -2, 0, -6, 0, -5],
  [5, 10, -7, -1, 1, 3, -1, -5, 0, 5, 1, -3, -1, 1, 7, -10, -5],
  [-5, 3, 0, 8, 8, 4, 2, 8, -10, 8, 2, 4, 8, 8, 0, 3, -5],
  [5, 7, 4, -4, 3, -9, 8, -2, 0, 2, -8, 9, -3, 4, -4, -7, -5],
  [-5, 6, -5, -5, -4, 2, 3, -3, -1, -3, 3, 2, -4, -5, -5, 6, -5],
  [5, 4, 3, -10, -1, 1, -4, -4, 0, 4, 4, -1, 1, 10, -3, -4, -5],
  [-5, 9, 2, 9, -3, -3, 0, 8, -11, 8, 0, -3, -3, 9, 2, 9, -5],
  [5, 1, -10, 2, -4, 2, 5, -3, 0, 3, -5, -2, 4, -2, 10, -1, -5],
  [-5, -11, -2, 6, 8, 10, 3, 1, 4, 1, 3, 10, 8, 6, -2, -11, -5]
]

def outside : Matrix (Fin 12) (Fin 12) ℤ := fromRows outerRows
def inside : Matrix (Fin 17) (Fin 17) ℤ := fromRows middleRows

theorem lower_left_zero :
    ∀ i : Fin 17, ∀ j : Fin 12, reduced (reorder (.inr i)) (reorder (.inl j)) = 0 := by
  decide +kernel

theorem check_outer :
    ∀ i j : Fin 12, rho (outside i j) = reduced (reorder (.inl i)) (reorder (.inl j)) := by
  decide +kernel

theorem check_middle :
    ∀ i j : Fin 17, rho (inside i j) = reduced (reorder (.inr i)) (reorder (.inr j)) := by
  decide +kernel

def topRight : Matrix (Fin 12) (Fin 17) (ZMod 23) :=
  fun i j => reduced (reorder (.inl i)) (reorder (.inr j))

theorem block_form : reduced.submatrix reorder reorder =
    Matrix.fromBlocks (outside.map rho) topRight 0 (inside.map rho) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · exact (check_outer i j).symm
  · rfl
  · exact lower_left_zero i j
  · exact (check_middle i j).symm

theorem permanent_mod_factor :
    rho (speziaMatrix 29).permanent = rho outside.permanent * rho inside.permanent := by
  rw [← Matrix.permanent_map_ring]
  change reduced.permanent = _
  rw [← Matrix.permanent_reindex_equiv reorder reduced, block_form,
    Matrix.permanent_fromBlocks_zero₂₁, Matrix.permanent_map_ring, Matrix.permanent_map_ring]

end SpeziaMod29
