import OrbitPropagation
import InverseDisk

/-!
STATUS: PARTIAL. Uniform error along the actual inverse logarithmic iterates
starting anywhere in the half-plane Re z ≥ 37. The closed disk result gives
both the growth of the iterates and the bounds for their multiplier and
polynomial defects. The remaining hypotheses specify the functional equation
for V along this orbit and its limiting value. The certificate identifies
this V with the analytic parabolic coordinate in the contour integral.
Source: https://github.com/Mapika/open-math-agents/tree/3620af46431733f31c6abbc73ac05ebebbb721d3/research/bell-level-ratio
-/
namespace BellOrbit
open Complex Filter Topology
noncomputable section

def inverseStep (z : ℂ) := 2/Complex.log (1+2/z)

private theorem inv_mem {z : ℂ} (hz : 37 ≤ z.re) :
    z ≠ 0 ∧ ‖z⁻¹‖ ≤ 1/37 ∧ ‖z⁻¹‖ ≤ 1/5 := by
  have h : 37 ≤ ‖z‖ := hz.trans z.re_le_norm
  have b : ‖z⁻¹‖ ≤ 1/37 := by
    rw [norm_inv,one_div]
    exact inv_anti₀ (by norm_num) h
  exact ⟨norm_pos_iff.mp (by linarith),b,b.trans (by norm_num)⟩

private theorem increment (z : ℂ) (hz : z≠0) :
    inverseStep z = z+1+BellDisk.d z⁻¹ := by
  unfold inverseStep BellDisk.d BellJet.Q
  rw [show 2*z⁻¹=2/z by rfl,inv_div]
  by_cases hL : Complex.log (1+2/z)=0
  · rw [hL]; simp
  · field_simp; ring

theorem real_growth {z : ℂ} (hz : 37 ≤ z.re) : z.re+1/2 ≤ (inverseStep z).re := by
  obtain ⟨nz,b,mem⟩ := inv_mem hz
  have d := BellDisk.d_disk (inv_ne_zero nz) mem
  have lo := Complex.abs_re_le_norm (BellDisk.d z⁻¹)
  have low := neg_le_of_abs_le lo
  rw [increment z nz]
  simp only [add_re,one_re]
  linarith

private theorem eval_cont (s : List ℚ) : Continuous (BellJet.eval s : ℂ → ℂ) := by
  induction s with
  | nil => exact continuous_const
  | cons a s ih => exact continuous_const.add (continuous_id.mul ih)

/-- A uniform estimate on every half-plane orbit, derived from the closed disk certificate. -/
theorem disk_to_orbit (z : ℂ) (hz : 37 ≤ z.re) (V : ℂ → ℂ)
    (hV : ∀ j : ℕ, V (inverseStep^[j] z) =
      BellJet.multiplier (inverseStep^[j] z)⁻¹ * V (inverseStep^[j+1] z))
    (hlim : Tendsto (fun j : ℕ => V (inverseStep^[j] z)) atTop (𝓝 1)) :
    ‖V z - BellJet.eval BellInverse.coefficients z⁻¹‖ ≤
      114*Real.exp 6*(5/(37:ℝ))^38*3 := by
  let orbit (j : ℕ) := inverseStep^[j] z
  have step (j : ℕ) : orbit (j+1) = inverseStep (orbit j) := Function.iterate_succ_apply' ..
  have growth (j : ℕ) : 37+(j:ℝ)/2 ≤ (orbit j).re := by
    induction j with
    | zero => simpa [orbit] using hz
    | succ j ih =>
      rw [step,Nat.cast_succ]
      have g := real_growth (z:=orbit j) (by linarith [Nat.cast_nonneg (α:=ℝ) j])
      linarith
  have mem (j : ℕ) := inv_mem (z:=orbit j) (by linarith [growth j,Nat.cast_nonneg (α:=ℝ) j])
  have lim : Tendsto (fun j => (orbit j)⁻¹) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a:=fun j : ℕ => 2*(1/((j:ℝ)+1)))
    · intro j
      rw [norm_inv]
      have h : ((j:ℝ)+1)/2 ≤ ‖orbit j‖ := by
        linarith [growth j,Complex.re_le_norm (orbit j)]
      calc
        _ ≤ (((j:ℝ)+1)/2)⁻¹ := inv_anti₀ (by positivity) h
        _ = _ := by rw [inv_div]; ring
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2
  refine orbit_bound orbit V step growth ?_ ?_ hV hlim ?_
  · intro j
    simpa [norm_inv,div_eq_mul_inv] using BellDisk.epsilon_disk (inv_ne_zero (mem j).1) (mem j).2.2
  · intro j
    simpa [BellJet.regularDefect,inv_ne_zero (mem j).1] using BellDisk.defect_disk (mem j).2.2
  · have v : BellJet.eval BellInverse.coefficients (0:ℂ) = 1 := by
      change BellJet.eval (_ :: _) (0:ℂ) = _
      rw [BellJet.eval_cons]; norm_num
    simpa only [v,Function.comp_def] using ((eval_cont BellInverse.coefficients).continuousAt.tendsto.comp lim)

#print axioms disk_to_orbit
end
end BellOrbit
