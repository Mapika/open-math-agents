import Unsolved.Direct.BoydLargeFloor

namespace BoydLargeFloor
open PowerSeries

/-- The generating series of the floor orbit, with the original zero-based indexing. -/
noncomputable def orbitSeries (a : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => ((window a n).1 : ℤ))

/-- The polynomial printed on page 338, interpreted in the formal power series ring. -/
noncomputable def printedF (a : ℕ) : PowerSeries ℤ :=
  C (a : ℤ) + X - X ^ 2 - X ^ 4 - X ^ 22

/-- Refutation directly in the formal power series ring, at a parameter inside Boyd's range. -/
theorem printed_series_fails :
    (1 + X - X * printedF 2850) * orbitSeries 2850 ≠ printedF 2850 := by
  intro h
  have hd : (1 + X - X * printedF 2850 : PowerSeries ℤ) =
      1 + C (-2849 : ℤ) * X ^ 1 - X ^ 2 + X ^ 3 + X ^ 5 + X ^ 23 := by
    have hc : (C (-2849 : ℤ) : PowerSeries ℤ) = 1 - C (2850 : ℤ) := by
      rw [← map_one (C (R := ℤ)), ← map_sub]
      rfl
    rw [hc, printedF]
    ring
  rw [hd] at h
  have h18 := congrArg (PowerSeries.coeff (R := ℤ) 18) h
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
    coeff_C_mul, coeff_X_pow_mul', printedF, coeff_C, coeff_X, coeff_X_pow,
    orbitSeries, coeff_mk] at h18
  exact (by decide : ¬ _) h18

#print axioms printed_series_fails

end BoydLargeFloor
