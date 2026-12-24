import ExpandedCoefficient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

open Polynomial

namespace SpeziaTensor

noncomputable def columnPoly (R : Type*) [CommRing R] (n j : ℕ) : R[X] :=
  (1 - X)^j * (1 + X)^(n - 1 - j)

variable {p : ℕ} [Fact p.Prime]

private theorem negative_pow_expand (e b : ℕ) :
    (1 - X : (ZMod p)[X])^(b * p^e) =
      expand (ZMod p) (p^e) ((1 - X)^b) := by
  rw [Nat.mul_comm b (p^e), pow_mul, sub_pow_expChar_pow, one_pow]
  simp

private theorem positive_pow_expand (e b : ℕ) :
    (1 + X : (ZMod p)[X])^(b * p^e) =
      expand (ZMod p) (p^e) ((1 + X)^b) := by
  rw [Nat.mul_comm b (p^e), pow_mul, add_pow_expChar_pow, one_pow]
  simp

theorem column_small_digit (e k r b s : ℕ) (hb : b ≤ k) (hs : s < r) :
    columnPoly (ZMod p) (k * p^e + r) (b * p^e + s) =
      expand (ZMod p) (p^e) (columnPoly (ZMod p) (k + 1) b) *
        columnPoly (ZMod p) r s := by
  have he : b * p^e + (k - b) * p^e = k * p^e := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hb]
  have complement :
      k * p^e + r - 1 - (b * p^e + s) = (k-b) * p^e + (r-1-s) := by omega
  simp only [columnPoly, complement, show k+1-1-b = k-b by omega, pow_add]
  rw [negative_pow_expand, positive_pow_expand, map_mul]
  ring

theorem column_large_digit (e k r b s : ℕ) (hb : b < k) (hs : s < p^e) :
    columnPoly (ZMod p) (k * p^e + r) (b * p^e + s) =
      expand (ZMod p) (p^e) (columnPoly (ZMod p) k b) *
        columnPoly (ZMod p) (p^e + r) s := by
  have he : b * p^e + (k-1-b) * p^e + p^e = k * p^e := by
    rw [← Nat.add_mul, ← Nat.succ_mul]
    have equality : (b+(k-1-b)).succ = k := by omega
    rw [equality]
  have complement :
      k * p^e + r - 1 - (b * p^e + s) = (k-1-b) * p^e + (p^e+r-1-s) := by omega
  simp only [columnPoly, complement, pow_add]
  rw [negative_pow_expand, positive_pow_expand, map_mul]
  ring

theorem column_degree {R : Type*} [CommRing R] (n j : ℕ) (hj : j < n) :
    (columnPoly R n j).natDegree ≤ n-1 := by
  have hx : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
  have h1 : (1 : R[X]).natDegree ≤ 1 := by simp
  have hm : (1 - X : R[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le h1 hx)
  have hp : (1 + X : R[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le h1 hx)
  have h : (columnPoly R n j).natDegree ≤ j * 1 + (n-1-j) * 1 :=
    natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_pow_le.trans (Nat.mul_le_mul_left j hm))
      (natDegree_pow_le.trans (Nat.mul_le_mul_left (n-1-j) hp)))
  omega

theorem coefficient_small_digit (e k r a b s t : ℕ) (hr : r ≤ p^e)
    (hb : b ≤ k) (hs : s < r) (ht : t < p^e) :
    (columnPoly (ZMod p) (k * p^e + r) (b * p^e + s)).coeff (a*p^e+t) =
      (columnPoly (ZMod p) (k+1) b).coeff a * (columnPoly (ZMod p) r s).coeff t := by
  rw [column_small_digit e k r b s hb hs]
  apply coefficient_no_carry (pow_pos (Nat.Prime.pos Fact.out) _) ht
  have degree := column_degree (R := ZMod p) r s hs
  omega

theorem coefficient_large_digit (e k r a b s t : ℕ)
    (hb : b < k) (hs : s < p^e) (ht : t < p^e) (hrt : r ≤ t) :
    (columnPoly (ZMod p) (k * p^e + r) (b * p^e + s)).coeff (a*p^e+t) =
      (columnPoly (ZMod p) k b).coeff a * (columnPoly (ZMod p) (p^e+r) s).coeff t := by
  rw [column_large_digit e k r b s hb hs]
  apply coefficient_no_carry (pow_pos (Nat.Prime.pos Fact.out) _) ht
  have degree := column_degree (R := ZMod p) (p^e+r) s (by omega)
  omega

end SpeziaTensor
