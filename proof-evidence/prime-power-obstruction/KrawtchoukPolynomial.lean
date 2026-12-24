/- The lemmas in this file are due to AlyciaBHZ.
See https://github.com/lean4human/L4H-20261223-231553-6293-SpeziaKrawtchoukPermanentZeros/issues/3#issuecomment-8014791784. -/
import Target
import Mathlib
open Polynomial
namespace Kr
theorem expansion (a : ℤ) (b : ℤ[X]) (i j m : ℕ) :
    (((C a*X + b)^j)*(1+X)^m).coeff i =
    ∑ k ∈ Finset.range (min i j + 1), a^k * (j.choose k : ℤ) *
      (b^(j-k)*(1+X)^m).coeff (i-k) := by
  rw [add_pow,Finset.sum_mul,finsetSum_coeff]
  have term (k : ℕ) :
      (((C a*X)^k * b^(j-k) * (j.choose k : ℤ[X]) * (1+X)^m).coeff i) =
      a^k * (j.choose k : ℤ) * (if k ≤ i then (b^(j-k)*(1+X)^m).coeff (i-k) else 0) := by
    have eq : (C a*X)^k * b^(j-k) * (j.choose k : ℤ[X]) * (1+X)^m =
        C (a^k * (j.choose k : ℤ)) * ((b^(j-k)*(1+X)^m)*X^k) := by
      simp only [map_mul,map_pow,map_natCast]
      ring
    rw [eq,coeff_C_mul,coeff_mul_X_pow']
  simp_rw [term]
  symm
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono (show min i j + 1 ≤ j+1 by omega)) ?_)
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [ite_eq_left (by omega : k ≤ i)]
  · intro k hk hn
    simp only [Finset.mem_range] at hk hn
    rw [ite_eq_right (by omega : ¬k ≤ i),mul_zero]

theorem entry {n : ℕ} (i j : Fin n) :
    speziaMatrix n i j = (((1-X)^j.val)*(1+X)^(n-1-j.val) : ℤ[X]).coeff i.val := by
  simpa [speziaMatrix,coeff_one_add_X_pow,sub_eq_neg_add] using
    (expansion (-1) 1 i.val j.val (n-1-j.val)).symm

variable {p q r : ℕ} [Fact p.Prime]

theorem col {n : ℕ} (i j : Fin n) :
    (speziaMatrix n i j : ZMod p) =
      (((1-X)^j.val)*(1+X)^(n-1-j.val) : (ZMod p)[X]).coeff i.val := by
  rw [entry]
  let f := Int.castRingHom (ZMod p)
  change f _ = _
  rw [← coeff_map]
  simp

end Kr
