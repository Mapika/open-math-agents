import Mathlib

/-!
STATUS: PARTIAL

Sufficiency in the uniform strict-ratio cubic classification. The strict sequence
starts at a, ab and takes the greatest integer strictly below the quotient of
the previous square by its predecessor. The fixed Barker instances A022027
and A022028 have earlier Lean proofs by agchua (open-math-agents PRs 17728
and 17122). The uniform determinant comparison follows the R86 cubic
manuscript, using the simpler integral growth bound b−1. See the 30 November
2026 R86 entries in TARGETS.md for the primary-source and software search.
-/

namespace StrictCubic

/-- Integer division here gives the greatest integer strictly below y²/x when x>0. -/
def orbit (a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => a*b
  | n+2 => (orbit a b (n+1)^2 - 1) / orbit a b n

/-- All integers strictly below the rational quotient are exactly those bounded by
the integer update, also when the rational quotient is an integer. -/
theorem le_strict_update_iff (x y z : ℤ) (hx : 0 < x) :
    z ≤ (y^2-1)/x ↔ (z : ℚ) < (y : ℚ)^2 / (x : ℚ) := by
  rw [Int.le_ediv_iff_mul_le hx, lt_div_iff₀ (show (0:ℚ) < x by exact_mod_cast hx)]
  have h : ((z : ℚ)*x < (y : ℚ)^2) ↔ z*x < y^2 := by norm_cast
  rw [h]
  omega

/-- Coefficients of (a−X²)/(1−bX+mX³), specified by coefficient comparison. -/
def coeff (a b m : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => a*b
  | 2 => a*b^2 - 1
  | n+3 => b*coeff a b m (n+2) - m*coeff a b m n

private theorem next (a b m : ℤ) (n : ℕ) :
    coeff a b m (n+3) = b*coeff a b m (n+2) - m*coeff a b m n := by
  rw [coeff]

private def det (c : ℕ → ℤ) (n : ℕ) := c (n+1)^2 - c n * c (n+2)

private theorem det_step (a b m : ℤ) (n : ℕ) :
    det (coeff a b m) (n+3) =
      b*m * det (coeff a b m) (n+1) + m^2 * det (coeff a b m) n := by
  unfold det
  rw [show n+3+2 = (n+2)+3 by omega, next a b m (n+2)]
  rw [show n+3+1 = (n+1)+3 by omega, next a b m (n+1)]
  rw [show n+1+2 = n+3 by omega, next a b m n]
  ring

private theorem growth (a b m : ℤ) (ha : 2 ≤ a) (hm : 1 ≤ m) (hb : b = a*m) :
    ∀ n, 0 < coeff a b m n ∧ (b-1)*coeff a b m n ≤ coeff a b m (n+1) := by
  have hbm : 2*m ≤ b := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (by omega : 0 ≤ m), hb]
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    change 0 < a ∧ (b-1)*a ≤ a*b
    constructor <;> nlinarith
  | one =>
    change 0 < a*b ∧ (b-1)*(a*b) ≤ a*b^2-1
    have hab := mul_pos (by omega : 0 < a) (by omega : 0 < b)
    constructor <;> nlinarith only [hab]
  | more n h₀ h₁ =>
    obtain ⟨px, hxy⟩ := h₀
    obtain ⟨py, hyz⟩ := h₁
    have hmx : m * coeff a b m n ≤ coeff a b m (n+1) :=
      (mul_le_mul_of_nonneg_right (by omega : m ≤ b-1) px.le).trans hxy
    have hy : coeff a b m (n+1) ≤ coeff a b m (n+2) :=
      (le_mul_of_one_le_left py.le (by omega : 1 ≤ b-1)).trans hyz
    refine ⟨py.trans_le hy, ?_⟩
    rw [show n+2+1 = n+3 by omega, next]
    nlinarith only [hmx.trans hy]

private theorem super_step (a b m : ℤ) (ha : 2 ≤ a) (hm : 1 ≤ m)
    (hb : b = a*m) (n : ℕ) :
    b*m * coeff a b m (n+1) + m^2 * coeff a b m n ≤ coeff a b m (n+3) := by
  have hbm : 2*m ≤ b := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (by omega : 0 ≤ m), hb]
  by_cases h : b = 2
  · have hm' : m = 1 := by omega
    subst m
    have ha' : a = 2 := by omega
    subst a
    subst b
    have fib (k : ℕ) : coeff 2 2 1 (k+2) = coeff 2 2 1 (k+1) + coeff 2 2 1 k + 1 := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [show k+1+2 = k+3 by omega, next]
        linarith
    have f₀ := fib n
    have f₁ := fib (n+1)
    linarith
  · have hmm : m+1 ≤ b-1 := by omega
    obtain ⟨px,hxy⟩ := growth a b m ha hm hb n
    obtain ⟨py,hyz⟩ := growth a b m ha hm hb (n+1)
    have h₁ : m * coeff a b m n ≤ coeff a b m (n+1) :=
      (mul_le_mul_of_nonneg_right (by omega : m ≤ b-1) px.le).trans hxy
    have h₂ : (m+1) * coeff a b m (n+1) ≤ coeff a b m (n+2) :=
      (mul_le_mul_of_nonneg_right hmm py.le).trans hyz
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by omega : 0 ≤ b)
    have h₄ := mul_le_mul_of_nonneg_left h₁ (by omega : 0 ≤ m+1)
    have h₅ := mul_le_mul_of_nonneg_right (by omega : m+1 ≤ b) py.le
    rw [next]
    nlinarith only [h₃, h₄, h₅]

private theorem threeStep {P : ℕ → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2)
    (h : ∀ n, P n → P (n+1) → P (n+2) → P (n+3)) : ∀ n, P n
  | 0 => h₀
  | 1 => h₁
  | 2 => h₂
  | n+3 => h n (threeStep h₀ h₁ h₂ h n) (threeStep h₀ h₁ h₂ h (n+1))
                 (threeStep h₀ h₁ h₂ h (n+2))

theorem determinant_bounds (a b m : ℤ) (ha : 2 ≤ a) (hm : 1 ≤ m) (hb : b = a*m) :
    ∀ n, 0 < det (coeff a b m) n ∧ det (coeff a b m) n ≤ coeff a b m n := by
  have hbm : 2*m ≤ b := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (by omega : 0 ≤ m), hb]
  apply threeStep
  · have H : det (coeff a b m) 0 = a := by norm_num [det, coeff]; ring
    rw [H]
    change 0 < a ∧ a ≤ a
    omega
  · have H : det (coeff a b m) 1 = 1 := by subst b; norm_num [det, coeff]; ring
    rw [H]
    change 0 < (1:ℤ) ∧ 1 ≤ a*b
    have hab := mul_pos (by omega : 0 < a) (by omega : 0 < b)
    omega
  · have H : det (coeff a b m) 2 = b^2 := by subst b; norm_num [det, coeff]; ring
    rw [H]
    change 0 < b^2 ∧ b^2 ≤ a*b^2 - 1
    have hsq := sq_pos_of_pos (by omega : 0 < b)
    have hp := mul_pos (by omega : 0 < a-1) hsq
    constructor <;> nlinarith only [hsq, hp]
  · intro n h₀ h₁ _
    have hb' : 0 < b*m := mul_pos (by omega) (by omega)
    have hm' : 0 < m^2 := sq_pos_of_pos (by omega)
    rw [det_step]
    constructor
    · exact add_pos (mul_pos hb' h₁.1) (mul_pos hm' h₀.1)
    · exact (add_le_add (mul_le_mul_of_nonneg_left h₁.2 hb'.le)
          (mul_le_mul_of_nonneg_left h₀.2 hm'.le)).trans (super_step a b m ha hm hb n)

/-- At every index the literal strict orbit equals the cubic candidate. -/
theorem orbit_eq_coeff (a b m : ℤ) (ha : 2 ≤ a) (hm : 1 ≤ m) (hb : b = a*m) :
    ∀ n, orbit a b n = coeff a b m n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n hx hy =>
    rw [orbit, hx, hy, Int.ediv_eq_iff_of_pos (growth a b m ha hm hb n).1]
    obtain ⟨hpos, hub⟩ := determinant_bounds a b m ha hm hb n
    unfold det at hpos hub
    constructor <;> nlinarith only [hpos, hub]

/-- Every term is positive and the strict orbit satisfies the cubic from its first window. -/
theorem positive_cubic (a b m : ℤ) (ha : 2 ≤ a) (hm : 1 ≤ m) (hb : b = a*m) (n : ℕ) :
    0 < orbit a b n ∧ orbit a b (n+3) = b*orbit a b (n+2) - m*orbit a b n := by
  simp only [orbit_eq_coeff a b m ha hm hb]
  exact ⟨(growth a b m ha hm hb n).1, next a b m n⟩

#print axioms orbit_eq_coeff
#print axioms positive_cubic

/-- The order-three Hankel determinant, expanded along the first row. -/
def hankel {R : Type*} [CommRing R] (x y z u v : R) : R :=
  x*(z*v-u^2) - y*(y*v-u*z) + z*(y*u-z^2)

theorem hankel_formula (a b m : ℤ) (hb : b = a*m) (n : ℕ) :
    hankel (coeff a b m n) (coeff a b m (n+1)) (coeff a b m (n+2))
      (coeff a b m (n+3)) (coeff a b m (n+4)) = (-m)^n := by
  induction n with
  | zero => subst b; norm_num [coeff, hankel]; ring
  | succ n ih =>
    rw [pow_succ, ← ih]
    change hankel _ _ _ _ (coeff a b m ((n+2)+3)) = _
    rw [next a b m (n+2)]
    rw [next a b m (n+1), next a b m n]
    unfold hankel
    ring

/-- No rational recurrence of order at most two can start at any index N.
An order-one (or zero) tail embeds here by taking its unused coefficients zero. -/
theorem no_eventual_order_two (a b m : ℤ) (ha : 2 ≤ a) (hm : 1 ≤ m) (hb : b = a*m)
    (N : ℕ) (p q : ℚ) :
    ¬ ∀ n ≥ N, (orbit a b (n+2) : ℚ) = p * orbit a b (n+1) + q * orbit a b n := by
  simp only [orbit_eq_coeff a b m ha hm hb]
  intro rec
  have H := hankel_formula a b m hb N
  have Hq : hankel (coeff a b m N : ℚ) (coeff a b m (N+1)) (coeff a b m (N+2))
      (coeff a b m (N+3)) (coeff a b m (N+4)) = ((-m : ℤ) : ℚ)^N := by
    unfold hankel at H ⊢
    exact_mod_cast H
  have hz : ((-m : ℤ) : ℚ)^N ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast (show -m ≠ 0 by omega)
  apply hz
  rw [← Hq, rec (N+2) (by omega), rec (N+1) (by omega), rec N le_rfl]
  unfold hankel
  ring

#print axioms hankel_formula
#print axioms no_eventual_order_two

/-- The generating series of the strict orbit, written without division. The
denominator has constant coefficient one, so this identity determines the series. -/
theorem generating_series (a b m : ℤ) (ha : 2 ≤ a) (hm : 1 ≤ m) (hb : b = a*m) :
    (1 - PowerSeries.C b * PowerSeries.X + PowerSeries.C m * PowerSeries.X^3)
      * PowerSeries.mk (orbit a b) = PowerSeries.C a - PowerSeries.X^2 := by
  rw [add_mul, sub_mul, one_mul, mul_assoc, mul_assoc]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_C, PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  match n with
  | 0 => simp [orbit]
  | 1 => simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, orbit, mul_comm]
  | 2 =>
    simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, orbit_eq_coeff a b m ha hm hb, coeff]
    ring
  | n+3 =>
    simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, (positive_cubic a b m ha hm hb n).2]

#print axioms le_strict_update_iff
#print axioms generating_series
end StrictCubic
