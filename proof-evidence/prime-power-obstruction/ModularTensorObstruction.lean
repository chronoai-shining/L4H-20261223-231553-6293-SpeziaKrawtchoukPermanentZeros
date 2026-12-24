import KrawtchoukPolynomial
import KrawtchoukFrobenius
import TensorPermanent
import TriangularPermanent

open Polynomial

namespace SpeziaTensor

abbrev Outer (k r : ℕ) := Fin (k+1) × Fin r
abbrev Inner (k q r : ℕ) := Fin k × Fin (q-r)

def indexCoords {k q r : ℕ} : Outer k r ⊕ Inner k q r → ℕ × ℕ
  | .inl i => (i.1.val, i.2.val)
  | .inr i => (i.1.val, r+i.2.val)

private theorem indexCoords_injective {k q r : ℕ} :
    Function.Injective (indexCoords : Outer k r ⊕ Inner k q r → ℕ × ℕ) := by
  intro x y h
  rcases x with x | x <;> rcases y with y | y
  · simp only [indexCoords, Prod.mk.injEq] at h
    exact congrArg Sum.inl (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · have h₂ := congrArg Prod.snd h
    change x.2.val = r+y.2.val at h₂
    exact (by omega : False).elim
  · have h₂ := congrArg Prod.snd h
    change r+x.2.val = y.2.val at h₂
    exact (by omega : False).elim
  · simp only [indexCoords, Prod.mk.injEq, Nat.add_left_cancel_iff] at h
    exact congrArg Sum.inr (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

private theorem residue_lt {k q r : ℕ} (hr : r<q) (i : Outer k r ⊕ Inner k q r) :
    (indexCoords i).2 < q := by
  rcases i with i | i
  · change i.2.val < q
    omega
  · change r + i.2.val < q
    omega

def indexEncode {k q r : ℕ} (hr : r<q) : Outer k r ⊕ Inner k q r → Fin (k*q+r)
  | .inl i => ⟨i.1.val*q+i.2.val, by
      have bound := Nat.mul_le_mul_right q (show i.1.val ≤ k by omega)
      omega⟩
  | .inr i => ⟨i.1.val*q+(r+i.2.val), by
      have step := Nat.mul_le_mul_right q (show i.1.val+1 ≤ k by omega)
      rw [Nat.add_mul, one_mul] at step
      have bound : r+i.2.val < q := by omega
      omega⟩

theorem indexEncode_val {k q r : ℕ} (hr : r<q) (i : Outer k r ⊕ Inner k q r) :
    (indexEncode hr i).val = (indexCoords i).1*q+(indexCoords i).2 := by cases i <;> rfl

theorem indexEncode_bijective {k q r : ℕ} (hr : r<q) :
    Function.Bijective (indexEncode (k := k) (q := q) hr) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro i j h
    apply indexCoords_injective
    have hv := congrArg Fin.val h
    rw [indexEncode_val, indexEncode_val] at hv
    have division (a t : ℕ) (ht : t<q) : (a*q+t)/q=a := by
      rw [Nat.mul_comm a q, Nat.mul_add_div (by omega : 0<q), Nat.div_eq_of_lt ht, Nat.add_zero]
    have quotient := congrArg (fun n : ℕ => n / q) hv
    rw [division _ _ (residue_lt hr i), division _ _ (residue_lt hr j)] at quotient
    have remainder := congrArg (fun n : ℕ => n % q) hv
    rw [Nat.mul_add_mod_of_lt (residue_lt hr i), Nat.mul_add_mod_of_lt (residue_lt hr j)] at remainder
    exact Prod.ext quotient remainder
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc
      (k+1)*r+k*(q-r) = k*(r+(q-r))+r := by ring
      _ = k*q+r := by rw [Nat.add_sub_of_le hr.le]

noncomputable def reindex {k q r : ℕ} (hr : r<q) :
    Outer k r ⊕ Inner k q r ≃ Fin (k*q+r) :=
  Equiv.ofBijective (indexEncode hr) (indexEncode_bijective hr)

@[simp] theorem reindex_inl {k q r : ℕ} (hr : r<q) (i : Outer k r) :
    (reindex hr (.inl i)).val = i.1.val*q+i.2.val := rfl

@[simp] theorem reindex_inr {k q r : ℕ} (hr : r<q) (i : Inner k q r) :
    (reindex hr (.inr i)).val = i.1.val*q+(r+i.2.val) := rfl

variable {p : ℕ} [Fact p.Prime]

def reduced (p n : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  (speziaMatrix n).map (Int.castRingHom (ZMod p))

theorem reduced_coeff (n : ℕ) (i j : Fin n) :
    reduced p n i j = (columnPoly (ZMod p) n j.val).coeff i.val := Kr.col i j

noncomputable def innerBase (p q r : ℕ) : Matrix (Fin (q-r)) (Fin (q-r)) (ZMod p) :=
  fun i j => (columnPoly (ZMod p) (q+r) (r+j.val)).coeff (r+i.val)

noncomputable def upperRight (e k r : ℕ) (hr : r<p^e) :
    Matrix (Outer k r) (Inner k (p^e) r) (ZMod p) :=
  fun i j => reduced p (k*p^e+r) (reindex hr (.inl i)) (reindex hr (.inr j))

theorem matrix_blocks (e k r : ℕ) (hr : r<p^e) :
    (reduced p (k*p^e+r)).submatrix (reindex hr) (reindex hr) =
      Matrix.fromBlocks (tensor (reduced p (k+1)) (reduced p r)) (upperRight e k r hr) 0
        (tensor (reduced p k) (innerBase p (p^e) r)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, tensor, reduced_coeff, reindex_inl]
    exact coefficient_small_digit e k r i.1.val j.1.val j.2.val i.2.val hr.le
      (by omega) j.2.isLt (by omega)
  · rfl
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, reduced_coeff,
      reindex_inr, reindex_inl]
    rw [coefficient_small_digit e k r i.1.val j.1.val j.2.val (r+i.2.val) hr.le
      (by omega) j.2.isLt (by have bound := i.2.isLt; omega)]
    have hdeg := column_degree (R := ZMod p) r j.2.val j.2.isLt
    have low : (columnPoly (ZMod p) r j.2.val).coeff (r+i.2.val) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by have bound := j.2.isLt; omega)
    rw [low, mul_zero]
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, tensor, reduced_coeff,
      reindex_inr, innerBase]
    exact coefficient_large_digit e k r i.1.val j.1.val (r+j.2.val) (r+i.2.val)
      j.1.isLt (by have bound := j.2.isLt; omega) (by have bound := i.2.isLt; omega) (by omega)

private theorem order_mod_two (e k r : ℕ) (hp : 2<p) :
    (k*p^e+r)%2 = (k+r)%2 := by
  have podd : p%2=1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).2 (by omega)
  have primePowerOdd (d : ℕ) : p^d%2=1 := by
    induction d with
    | zero => simp
    | succ i ih => rw [pow_succ, Nat.mul_mod, ih, podd]
  nth_rw 1 [Nat.add_mod]
  rw [Nat.mul_mod, primePowerOdd e]
  simp only [Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]

theorem primePower_residue_zero (e k r : ℕ) (hr : r<p^e) (hp : 2<p)
    (blockParity : (k%4=1 ∨ k%4=2) ∧ r%2=1 ∨ (k%4=2 ∨ k%4=3) ∧ r%2=0) :
    (Int.castRingHom (ZMod p)) (speziaMatrix (k*p^e+r)).permanent = 0 := by
  have qodd : p^e%2=1 := by simpa using order_mod_two e 1 0 hp
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h
    have := Nat.le_of_dvd (by decide : 0<2) hdiv
    omega
  rw [← Matrix.permanent_map_ring]
  change (reduced p (k*p^e+r)).permanent = 0
  rw [← Matrix.permanent_reindex_equiv (reindex hr) (reduced p (k*p^e+r)),
    matrix_blocks e k r hr, Matrix.permanent_fromBlocks_zero₂₁]
  rcases blockParity with ⟨h, rOdd⟩ | ⟨h, rEven⟩
  · have reflected : (k+1)%4=2 ∨ (k+1)%4=3 := by omega
    have zero := krawtchouk_tensor_permanent_zero (reduced p r) reflected rOdd two
    change (tensor (reduced p (k+1)) (reduced p r)).permanent = 0 at zero
    rw [zero, zero_mul]
  · have middleOdd : (p^e-r)%2=1 := by omega
    have zero := krawtchouk_tensor_permanent_zero (innerBase p (p^e) r) h middleOdd two
    change (tensor (reduced p k) (innerBase p (p^e) r)).permanent = 0 at zero
    rw [zero, mul_zero]

theorem primePower_obstruction (e k r : ℕ) (hr : r<p^e) (hp : 2<p)
    (blockParity : (k%4=1 ∨ k%4=2) ∧ r%2=1 ∨ (k%4=2 ∨ k%4=3) ∧ r%2=0) :
    (p : ℤ) ∣ (speziaMatrix (k*p^e+r)).permanent :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    (primePower_residue_zero e k r hr hp blockParity)

theorem primePower_obstruction_even (e k r : ℕ) (hr : r<p^e) (hp : 2<p)
    (evenOrder : (k*p^e+r)%2=0) (blockParity : k%4=1 ∨ k%4=2) :
    (p : ℤ) ∣ (speziaMatrix (k*p^e+r)).permanent := by
  rw [order_mod_two e k r hp] at evenOrder
  apply primePower_obstruction e k r hr hp
  omega

theorem primePower_obstruction_odd (e k r : ℕ) (hr : r<p^e) (hp : 2<p)
    (oddOrder : (k*p^e+r)%2=1) (blockParity : k%4=2 ∨ k%4=3) :
    (p : ℤ) ∣ (speziaMatrix (k*p^e+r)).permanent := by
  rw [order_mod_two e k r hp] at oddOrder
  apply primePower_obstruction e k r hr hp
  omega

end SpeziaTensor
