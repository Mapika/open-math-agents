import Mathlib

/-! STATUS: KNOWN
Finite precision for a logarithmic derivative in characteristic p.
In the Euler-product argument for Michael Ren's interpolation question
(MO 498708), only coefficients of degree less than p are needed. The
formal derivative multiplies the coefficient at index n by n. The
restriction is sharp, as the series X^p has zero derivative.
-/

namespace RenLogDerivative

open PowerSeries

/-- The same logarithmic derivative and constant term determine every
coefficient strictly below the characteristic. The equation is written
without division so the proof also applies to nonunits. -/
theorem agree_below_characteristic (p : ℕ) [Fact p.Prime]
    (A D Q : PowerSeries (ZMod p)) (h0 : coeff 0 D = coeff 0 Q)
    (hd : derivative (ZMod p) D = A * D)
    (hq : derivative (ZMod p) Q = A * Q) :
    ∀ n < p, coeff n D = coeff n Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => exact h0
    | succ n =>
      have hconv : coeff n (A * D) = coeff n (A * Q) := by
        rw [coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        intro ij hij
        have hsum : ij.1 + ij.2 = n := by simpa using hij
        rw [ih ij.2 (by omega) (by omega)]
      rw [← hd, ← hq, coeff_derivative, coeff_derivative] at hconv
      have hnz : (↑(n + 1) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hn
      exact mul_right_cancel₀ hnz (by simpa only [Nat.cast_add, Nat.cast_one] using hconv)

/-- The first coefficient outside the theorem can differ even for unit series. -/
theorem sharp_at_characteristic (p : ℕ) [Fact p.Prime] :
    ∃ D Q : PowerSeries (ZMod p), coeff 0 D = 1 ∧ coeff 0 Q = 1 ∧
      derivative (ZMod p) D = 0 ∧ derivative (ZMod p) Q = 0 ∧ coeff p D ≠ coeff p Q := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨1 + X ^ p, 1, ?_, coeff_zero_one, ?_, derivative_one, ?_⟩
  · simp [hp.ne']
  · simp [Derivation.leibniz_pow, nsmul_eq_mul]
    simpa only [map_natCast, map_zero] using congrArg (C (R := ZMod p)) (ZMod.natCast_self p)
  · simp [coeff_X_pow, coeff_one, hp.ne']

end RenLogDerivative

