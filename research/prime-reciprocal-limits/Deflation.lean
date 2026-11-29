import TailError
import InverseBound

/-! A linear approximation on a larger radius controls the inverse of the
deflated series. All norm bounds are absolute sums of real coefficients. -/
namespace PrimeReciprocal
open PowerSeries Finset

theorem inverse_after_deflation (D H G : PowerSeries ℝ) {v u : ℝ}
    (hv : v ≠ 0) (hu : 0 ≤ u) (hu1 : u < 1) (dc : constantCoeff D ≠ 0)
    (multiplier : Summable (fun n => ‖coeff n H‖))
    (identity : ((1-X)*D)*H = 1 - C v * X + G)
    (root_value : HasSum (fun n => coeff n G) (v-1))
    (a : ℕ → ℝ) (ha : Summable (fun n => ‖a n‖))
    (weight : ∀ n, coeff n G = a n * u^n)
    (margin : (∑' n, ‖a n‖)*(1-u)⁻¹ < ‖v‖) :
    ∃ U : PowerSeries ℝ, D*U=1 ∧ Summable (fun n => ‖coeff n U‖) := by
  let E := D*H - C v
  have diff : (1-X)*E = G - C (v-1) := by
    dsimp [E]
    simp only [map_sub,map_one]
    linear_combination identity
  have partial_sum (n : ℕ) : coeff n E = (∑ i ∈ range (n+1), coeff i G) - (v-1) := by
    induction n with
    | zero =>
      have h := congrArg (coeff 0) diff
      simpa only [sub_mul,one_mul,map_sub,coeff_zero_X_mul,sub_zero,coeff_zero_C,
        Nat.zero_add,sum_range_one] using h
    | succ n ih =>
      have h := congrArg (coeff (n+1)) diff
      simp only [sub_mul,one_mul,map_sub,coeff_succ_X_mul,coeff_C,
        Nat.succ_ne_zero,if_false,sub_zero] at h
      rw [sum_range_succ]
      linarith
  let tail (n : ℕ) := ∑' i, a (i+(n+1))*u^(i+(n+1))
  have coeffs (n : ℕ) : coeff n E = -tail n := by
    have split := root_value.summable.sum_add_tsum_nat_add (n+1)
    rw [root_value.tsum_eq] at split
    have ht : (∑' i, coeff (i+(n+1)) G) = tail n := by simp only [tail,weight]
    rw [ht] at split
    rw [partial_sum]
    linarith
  obtain ⟨st,bt⟩ := weighted_tails a hu hu1 ha
  have norm_eq (n : ℕ) : ‖coeff n E‖ = ‖tail n‖ := by rw [coeffs,norm_neg]
  have hn : Summable (fun n => ‖coeff n E‖) := by simpa only [norm_eq] using st
  have size : (∑' n, ‖coeff n E‖) < ‖v‖ := by simpa only [norm_eq] using bt.trans_lt margin
  let K := C v⁻¹ * H
  have hK (n : ℕ) : ‖coeff n K‖ = ‖v‖⁻¹ * ‖coeff n H‖ := by simp [K,coeff_C_mul,norm_mul]
  have sK : Summable (fun n => ‖coeff n K‖) := by simp_rw [hK];exact multiplier.mul_left _
  have residual : 1-K*D = -(C v⁻¹ * E) := by
    have one : (C v⁻¹ : PowerSeries ℝ)*C v = 1 := by rw [←map_mul,inv_mul_cancel₀ hv,map_one]
    dsimp [K,E]
    linear_combination -one
  have norm_res (n : ℕ) : ‖coeff n (1-K*D)‖ = ‖v‖⁻¹ * ‖coeff n E‖ := by
    simp only [residual,map_neg,norm_neg,coeff_C_mul,norm_mul,norm_inv]
  apply summable_inverse_of_approximation D K dc sK
  · simp_rw [norm_res];exact hn.mul_left _
  · simp_rw [norm_res,tsum_mul_left]
    have nv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    calc
      _ < ‖v‖⁻¹ * ‖v‖ := mul_lt_mul_of_pos_left size (inv_pos.mpr nv)
      _ = 1 := inv_mul_cancel₀ nv.ne'

end PrimeReciprocal
#print axioms PrimeReciprocal.inverse_after_deflation
