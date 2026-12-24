import ModularTensorObstruction

open SpeziaTensor

theorem spezia28_dvd_eleven : (11 : ℤ) ∣ (speziaMatrix 28).permanent := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact primePower_obstruction_even (p := 11) 1 2 6 (by decide) (by decide)
    (by decide) (Or.inr (by decide))

theorem spezia28_dvd_thirteen : (13 : ℤ) ∣ (speziaMatrix 28).permanent := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact primePower_obstruction_even (p := 13) 1 2 2 (by decide) (by decide)
    (by decide) (Or.inr (by decide))

theorem spezia25_dvd_seven : (7 : ℤ) ∣ (speziaMatrix 25).permanent := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact primePower_obstruction_odd (p := 7) 1 3 4 (by decide) (by decide)
    (by decide) (Or.inr (by decide))

theorem spezia29_dvd_thirteen : (13 : ℤ) ∣ (speziaMatrix 29).permanent := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact primePower_obstruction_odd (p := 13) 1 2 3 (by decide) (by decide)
    (by decide) (Or.inl (by decide))

#print axioms SpeziaTensor.matrix_blocks
#print axioms SpeziaTensor.primePower_obstruction
#print axioms spezia28_dvd_eleven
#print axioms spezia28_dvd_thirteen
#print axioms spezia25_dvd_seven
#print axioms spezia29_dvd_thirteen
