import Mathlib

/-!
# The limit of the equal-sign indices of the coefficients of exp(tanh(z)²)

Václav Kotěšovec asked for this limit in 2022, following a suggestion of Paul
D. Hanna. R. H. Hardin's A009277 is indexed from zero and uses the exponential
generating function. A354425 lists the matching indices beginning with 0, 2, 6
at positions 1, 2, 3. The explicit value below is the proposed answer.

Sources: https://oeis.org/A354425 and https://oeis.org/A009277.
The rational series convention follows the formalization of A354399 in #62087.
-/

namespace OMA.S_oeis_a354425

noncomputable def sinhS : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if Odd n then (1 : ℚ) / (n.factorial : ℚ) else 0)

noncomputable def coshS : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if Even n then (1 : ℚ) / (n.factorial : ℚ) else 0)

/-- The square of the formal hyperbolic tangent. -/
noncomputable def g : PowerSeries ℚ := (sinhS * coshS⁻¹)^2

/-- Hardin's A009277. The exponent has zero constant term, so the
coefficient of degree 2k uses only finitely many exponential summands. -/
noncomputable def A009277 (k : ℕ) : ℚ :=
  ((2*k).factorial : ℚ) * ∑ m ∈ Finset.range (2*k+1),
    PowerSeries.coeff (R := ℚ) (2*k) (g^m) / (m.factorial : ℚ)

def P (k : ℕ) : Prop := SignType.sign (A009277 k) = SignType.sign (A009277 (k+1))

/-- The zero-based enumeration index is one less than the OEIS position. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n-1)

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)^(3/2 : ℝ)) Filter.atTop
      (nhds (Real.sqrt 2 * Real.pi^(5/2 : ℝ) / (3 : ℝ)^(9/4 : ℝ))) := by
  sorry

end OMA.S_oeis_a354425
