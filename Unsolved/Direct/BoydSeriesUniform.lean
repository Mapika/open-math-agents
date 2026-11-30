import Unsolved.Direct.BoydLargeFloorUniform
import Unsolved.Direct.BoydSeries

namespace BoydLargeFloor
open PowerSeries

/-- The coefficient computation is the cross-multiplied printed formula in ℤ⟦X⟧. -/
theorem residual_of_series {a : ℕ}
    (h : (1 + X - X * printedF a) * orbitSeries a = printedF a) (n : ℕ) :
    residual a n = 0 := by
  have hd : (1 + X - X * printedF a : PowerSeries ℤ) =
      1 + C (1 - (a : ℤ)) * X ^ 1 - X ^ 2 + X ^ 3 + X ^ 5 + X ^ 23 := by
    rw [map_sub, map_one, printedF]
    ring
  rw [hd] at h
  have hn := congrArg (PowerSeries.coeff (R := ℤ) n) h
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
    coeff_C_mul, coeff_X_pow_mul', printedF, coeff_C, coeff_X, coeff_X_pow,
    orbitSeries, coeff_mk] at hn
  have hnum : numerator a n =
      (if n = 0 then (a : ℤ) else 0) + (if n = 1 then 1 else 0) -
      (if n = 2 then 1 else 0) - (if n = 4 then 1 else 0) - (if n = 22 then 1 else 0) := by
    by_cases h0 : n = 0 <;> try subst n <;> try rfl
    by_cases h1 : n = 1 <;> try subst n <;> try rfl
    by_cases h2 : n = 2 <;> try subst n <;> try rfl
    by_cases h4 : n = 4 <;> try subst n <;> try rfl
    by_cases h22 : n = 22 <;> try subst n <;> try rfl
    simp [numerator, *]
  simpa only [residual, shift, Nat.zero_le, if_true, Nat.sub_zero, hnum, sub_eq_zero, sub_mul, one_mul] using hn

/-- Across the whole range a ≥ 9, the printed formal series identity is impossible. -/
theorem uniform_series_fails (a : ℕ) (ha : 9 ≤ a) :
    (1 + X - X * printedF a) * orbitSeries a ≠ printedF a := by
  intro h
  obtain ⟨n, _, hn⟩ := uniform_counterexample a ha
  exact hn (residual_of_series h n)

#print axioms uniform_series_fails

end BoydLargeFloor
