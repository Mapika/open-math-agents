import StrictCubic

/-!
STATUS: PARTIAL

Formalizes the converse in the 30 November 2026 R86 uniform cubic manuscript and
combines it with the sufficiency theorem. The equality is in rational formal
power series, allowing arbitrary positive integer inputs. Positivity at every
index enforces that all literal divisions are defined. See the R86 entries in
TARGETS.md for prior work, including Barker's fixed A022027 and A022028
conjectures and agchua's proofs. At degree five the integer coefficient forces
a to divide b. When a=1 the determinant at window two exceeds its allowed
upper bound by one.
-/

namespace StrictCubic

/-- Rational formal-series identity for the strict orbit, with the denominator
multiplied across. Its constant coefficient is one. -/
def SeriesIdentity (a b : ℤ) : Prop :=
  (1 - PowerSeries.C (b : ℚ) * PowerSeries.X +
      PowerSeries.C ((b : ℚ) / (a : ℚ)) * PowerSeries.X^3)
      * PowerSeries.mk (fun n => (orbit a b n : ℚ)) =
    PowerSeries.C (a : ℚ) - PowerSeries.X^2

private theorem identity_iff (a b : ℤ) (ha : 1 ≤ a) :
    SeriesIdentity a b ↔ orbit a b 2 = a*b^2-1 ∧
      ∀ n, a*orbit a b (n+3) = a*b*orbit a b (n+2) - b*orbit a b n := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  unfold SeriesIdentity
  rw [add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, PowerSeries.ext_iff]
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_C, PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  constructor
  · intro h
    constructor
    · have h₂ := h 2
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk] at h₂
      norm_num [show orbit a b 1 = a*b by rfl] at h₂
      exact_mod_cast (show (orbit a b 2 : ℚ) = (a : ℚ)*b^2-1 by linarith)
    · intro n
      have hn := h (n+3)
      simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk] at hn
      field_simp [ha'] at hn
      exact_mod_cast (show (a : ℚ)*orbit a b (n+3) =
          (a : ℚ)*b*orbit a b (n+2) - (b : ℚ)*orbit a b n by linarith)
  · rintro ⟨h₂, hr⟩ n
    match n with
    | 0 => simp [orbit]
    | 1 => simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, orbit, mul_comm]
    | 2 =>
      simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, h₂, show orbit a b 1 = a*b by rfl]
      ring
    | n+3 =>
      simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      field_simp [ha']
      have hq : (a : ℚ)*orbit a b (n+3) = (a : ℚ)*b*orbit a b (n+2) - (b : ℚ)*orbit a b n := by
        exact_mod_cast hr n
      linarith

/-- The uniform rational candidate gives the infinite positive strict orbit
exactly for a≥2 and a dividing b. -/
theorem classification (a b : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((∀ n, 0 < orbit a b n) ∧ SeriesIdentity a b) ↔ 2 ≤ a ∧ a ∣ b := by
  rw [identity_iff a b ha]
  constructor
  · rintro ⟨hp, h₂, hr⟩
    constructor
    · by_contra! h
      have ha₁ : a = 1 := by omega
      subst a
      have h₃ := hr 0
      have h₄ := hr 1
      change 1 * orbit 1 b 3 = 1*b*orbit 1 b 2 - b*1 at h₃
      change 1 * orbit 1 b 4 = 1*b*orbit 1 b 3 - b*(1*b) at h₄
      have h₃' : orbit 1 b 3 = b^3-2*b := by rw [h₂] at h₃; linarith
      have h₄' : orbit 1 b 4 = b^4-3*b^2 := by rw [h₃'] at h₄; linarith
      have hg := (Int.ediv_eq_iff_of_pos (hp 2)).mp
        (show (orbit 1 b 3 ^ 2 - 1)/orbit 1 b 2 = orbit 1 b 4 by rfl)
      rw [h₃', h₄', h₂] at hg
      linarith
    · refine ⟨orbit a b 5 - b*orbit a b 4 + b^3, ?_⟩
      have h₅ := hr 2
      change a * orbit a b 5 = a*b*orbit a b 4 - b*orbit a b 2 at h₅
      rw [h₂] at h₅
      linarith
  · rintro ⟨ha₂, m, hm⟩
    have hm₁ : 1 ≤ m := by
      by_contra! he
      have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ a) (by omega : m ≤ 0)
      omega
    refine ⟨fun n => (positive_cubic a b m ha₂ hm₁ hm n).1, ?_, ?_⟩
    · rw [orbit_eq_coeff a b m ha₂ hm₁ hm]
      rfl
    · intro n
      rw [(positive_cubic a b m ha₂ hm₁ hm n).2]
      linear_combination (orbit a b n) * hm

#print axioms classification
end StrictCubic
