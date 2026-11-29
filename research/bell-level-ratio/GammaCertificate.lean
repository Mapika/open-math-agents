import Mathlib
namespace BellQuadrature
open Real Finset MeasureTheory Set
noncomputable section
def integrand (x : ℝ) := exp (-x) * x^((2:ℝ)/3)
def poly (k : ℕ) (x : ℝ) := ∑ j ∈ range k, (-x)^j/(j.factorial:ℝ)
def moment (k : ℕ) : ℚ := ∑ j ∈ range k, (-64:ℚ)^j * 1024 /
    ((j.factorial:ℚ)*((j:ℚ)+5/3))

theorem tail : (∫ x in Ioi (64:ℝ), integrand x) ≤ 1/1000000000 := by
  have hi := Real.GammaIntegral_convergent (by norm_num : (0:ℝ)<5/3)
  norm_num at hi
  have hb : IntegrableOn integrand (Ioi 64) := hi.mono_set (Ioi_subset_Ioi (by norm_num))
  have g : IntegrableOn (fun x : ℝ => 2*exp ((-1/2)*x)) (Ioi 64) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) _).const_mul _
  have h := setIntegral_mono_on hb g measurableSet_Ioi (fun x hx => by
    change 64 < x at hx
    have le : x^((2:ℝ)/3) ≤ x := by
      simpa using rpow_le_rpow_of_exponent_le (by linarith : 1≤x) (by norm_num : (2:ℝ)/3 ≤ 1)
    have e := add_one_le_exp (x/2)
    unfold integrand
    calc
      _ ≤ exp (-x)*(2*exp (x/2)) := by gcongr; linarith
      _ = 2*exp ((-1/2)*x) := by rw [mul_left_comm,←Real.exp_add]; congr 2; ring)
  rw [MeasureTheory.integral_const_mul,integral_exp_mul_Ioi (by norm_num)] at h
  norm_num at h
  have E : (2:ℝ)^32 ≤ exp 32 := by
    rw [show (32:ℝ) = (32:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
  rw [Real.exp_neg] at h
  apply h.trans
  have e0 := Real.exp_pos 32
  field_simp
  norm_num at E
  linarith

theorem poly_error {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 64) :
    |exp (-x)-poly 230 x| ≤ 2*64^230/((230:ℕ).factorial:ℝ) := by
  have h := Complex.exp_bound' (n:=230) (x:=((-x:ℝ):ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs,abs_neg,abs_of_nonneg hx]
    norm_num; linarith)
  have h' : |exp (-x)-poly 230 x| ≤ x^230/((230:ℕ).factorial:ℝ)*2 := by
    rw [←Real.norm_eq_abs, ← Complex.norm_real]
    convert h using 1
    · simp [poly,Complex.ofReal_exp]
    · simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hx]
  calc
    _ ≤ _ := h'
    _ ≤ 64^230/((230:ℕ).factorial:ℝ)*2 := by gcongr
    _ = _ := by ring

theorem moment_integral (k : ℕ) :
    (∫ x : ℝ in 0..64, poly k x*x^((2:ℝ)/3)) = (moment k:ℝ) := by
  have point (x : ℝ) (hx : 0 ≤ x) (j : ℕ) :
      (-x)^j/(j.factorial:ℝ)*x^((2:ℝ)/3) =
      ((-1:ℝ)^j/j.factorial)*x^((j:ℝ)+2/3) := by
    rw [Real.rpow_add_of_nonneg hx (by positivity) (by norm_num), Real.rpow_natCast,
      show -x = (-1:ℝ)*x by ring, mul_pow]; ring
  have h64 (j : ℕ) : (64:ℝ)^((j:ℝ)+2/3+1) = 64^j*1024 := by
    rw [show (j:ℝ)+2/3+1=(j:ℝ)+5/3 by ring,Real.rpow_add (by norm_num),Real.rpow_natCast]
    congr 1
    rw [show (64:ℝ) = (4:ℝ)^ (3:ℕ) by norm_num,← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  calc
    _ = ∫ x : ℝ in 0..64, ∑ j ∈ range k,
        ((-1:ℝ)^j/j.factorial)*x^((j:ℝ)+2/3) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp only [poly,sum_mul,point x hx.1]
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (s := range k) (f := fun (j:ℕ) (x:ℝ) => ((-1:ℝ)^j/j.factorial)*x^((j:ℝ)+2/3)) (fun i _ => (Continuous.const_mul
        (Real.continuous_rpow_const (by positivity : 0 ≤ (i:ℝ)+2/3)) _).intervalIntegrable _ _)]
      unfold moment
      push_cast
      apply sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) j])),
        h64,Real.zero_rpow (by positivity)]
      rw [show (-64:ℝ) = (-1:ℝ)*64 by norm_num, mul_pow]
      have hj : 0 < (j:ℝ)+5/3 := by positivity
      have hf : 0 < (j.factorial:ℝ) := by positivity
      field_simp
      ring
end
end BellQuadrature

open Real Finset MeasureTheory Set
noncomputable section
namespace BellQuadrature
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem numerical : (902745292:ℚ)/10^9 < moment 230 ∧ moment 230 < (902745294:ℚ)/10^9 := by
  decide +kernel

theorem gamma_bound : (90274529:ℝ)/10^8 < Real.Gamma (5/3) ∧ Real.Gamma (5/3) < (90274531:ℝ)/10^8 := by
  have hi := Real.GammaIntegral_convergent (by norm_num : (0:ℝ)<5/3)
  norm_num at hi
  have hi' : IntegrableOn integrand (Ioi 0) := hi
  have hsplit := intervalIntegral.integral_interval_add_Ioi hi' (hi'.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤64)))
  have heq : Real.Gamma (5/3) = ∫ x in Ioi 0, integrand x := by
    rw [Real.Gamma_eq_integral (by norm_num)]
    norm_num [integrand]
  have hp : Continuous (fun x : ℝ => x^((2:ℝ)/3)) := Real.continuous_rpow_const (by norm_num)
  have hc : Continuous integrand := (Real.continuous_exp.comp continuous_neg).mul hp
  have hc' : Continuous (fun x : ℝ => poly 230 x*x^((2:ℝ)/3)) := by
    apply Continuous.mul _ hp
    unfold poly
    fun_prop
  have hdiff := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := (64:ℝ)) (f := fun x => integrand x - poly 230 x*x^((2:ℝ)/3))
    (C := (2*64^230/((230:ℕ).factorial:ℝ))*16) (fun x hx => by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have hx0 := hx.1.le
      have h64 : (64:ℝ)^((2:ℝ)/3)=16 := by
        rw [show (64:ℝ) = (4:ℝ)^(3:ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
        norm_num
      have hz := Real.rpow_le_rpow hx0 hx.2 (by norm_num : (0:ℝ)≤2/3)
      rw [h64] at hz
      rw [integrand, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0 _)]
      exact mul_le_mul (poly_error hx0 hx.2) hz (Real.rpow_nonneg hx0 _) (by positivity))
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),moment_integral,Real.norm_eq_abs] at hdiff
  have err : (2*64^230/((230:ℕ).factorial:ℝ))*16*|64-0| ≤ 1/10^9 := by norm_num [Nat.factorial]
  have hdiff' := abs_le.mp (hdiff.trans err)
  have ht : 0 ≤ ∫ x in Ioi (64:ℝ), integrand x := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by exact (le_of_lt (lt_trans (by norm_num) hx))) _)
  have hnum : (902745292:ℝ)/10^9 < (moment 230:ℝ) ∧ (moment 230:ℝ) < (902745294:ℝ)/10^9 := by
    have h := And.intro (Rat.cast_lt (K := ℝ) |>.mpr numerical.1) (Rat.cast_lt (K := ℝ) |>.mpr numerical.2)
    push_cast at h
    exact h
  rw [heq]
  constructor <;> linarith [tail, hnum.1, hnum.2, hdiff'.1, hdiff'.2]
end BellQuadrature

#print axioms BellQuadrature.gamma_bound
