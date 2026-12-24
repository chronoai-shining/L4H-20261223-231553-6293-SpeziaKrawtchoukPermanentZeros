import Mathlib.Algebra.Polynomial.Expand

open Polynomial Finset

namespace SpeziaTensor

theorem coefficient_no_carry {R : Type*} [CommSemiring R]
    {q a t : ℕ} (hq : 0 < q) (ht : t < q) (high low : R[X])
    (degree : low.natDegree < q + t) :
    ((expand R q high) * low).coeff (a * q + t) = high.coeff a * low.coeff t := by
  classical
  rw [coeff_mul]
  rw [Finset.sum_eq_single (a * q, t)]
  · simp [coeff_expand_mul hq]
  · rintro ⟨i,j⟩ hij hne
    obtain sum := Finset.mem_antidiagonal.mp hij
    by_cases large : low.natDegree < j
    · simp [coeff_eq_zero_of_natDegree_lt large]
    · by_cases hd : q ∣ i
      · have mod₀ := Nat.mod_eq_zero_of_dvd hd
        have hmod : j % q = t := by
          have eqmod := congrArg (fun v : ℕ => v % q) sum
          rwa [Nat.add_mod i j, mod₀, zero_add, Nat.mod_mod,
            Nat.add_mod (a*q) t, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht] at eqmod
        have split := Nat.mod_add_div j q
        rw [hmod] at split
        have zd : j / q = 0 := by
          by_contra nz
          have hmul := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero nz)
          omega
        have jt : j = t := by rw [zd, mul_zero, add_zero] at split; exact split.symm
        have ia : i = a*q := by omega
        exact (hne (Prod.ext ia jt)).elim
      · simp [coeff_expand hq, hd]
  · intro absent
    exact (absent (Finset.mem_antidiagonal.mpr rfl)).elim

end SpeziaTensor
