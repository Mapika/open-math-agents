import InverseDefect

/-!
STATUS: PARTIAL. This formalizes the propagation estimate in the A261280
higher Bell constant certificate, using the actual logarithmic multiplier and
degree-36 polynomial of the certificate. The hypotheses are the two disk
estimates along the orbit, its half-plane growth, the functional equation for
V and convergence of the two terminal values. A finite telescoping estimate
bounds both the weight of all accumulated defects and the terminal remainder.
Source: https://github.com/Mapika/open-math-agents/tree/3620af46431733f31c6abbc73ac05ebebbb721d3/research/bell-level-ratio
-/

namespace BellOrbit
open Finset Filter Complex Topology
noncomputable section

private def weight (j : ℕ) : ℝ := 74 / (74 + (j:ℝ))

private theorem weight_step (k j : ℕ) (hk : 0 < k) :
    weight (j+1)^(k+1) ≤ (74/(k:ℝ)) * (weight j^k - weight (j+1)^k) := by
  let y : ℝ := 74 + (j:ℝ)
  have hy : 0 < y := by dsimp [y]; positivity
  have hy' : 0 < y+1 := by positivity
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have w : weight (j+1) = 74/(y+1) := by unfold weight y; push_cast; ring
  have wpos : 0 ≤ weight (j+1) := by rw [w]; positivity
  have ratio : weight j = weight (j+1) * (1 + 1/y) := by
    rw [w]; change 74/y = _
    field_simp
  have bern : 1+(k:ℝ)*(1/y) ≤ (1+1/y)^k := by
    exact one_add_mul_le_pow (by linarith [show 0 ≤ 1/y by positivity]) k
  have sm : (k:ℝ)/(y+1) ≤ (1+1/y)^k - 1 := by
    have := div_le_div_of_nonneg_left hk'.le hy (by linarith : y ≤ y+1)
    linarith [show (k:ℝ)*(1/y) = k/y by ring]
  have lo := mul_le_mul_of_nonneg_left sm (pow_nonneg wpos k)
  rw [ratio,mul_pow,pow_succ]
  calc
    weight (j+1)^k * weight (j+1) =
        (74/(k:ℝ)) * (weight (j+1)^k * ((k:ℝ)/(y+1))) := by rw [w]; field_simp
    _ ≤ (74/(k:ℝ)) * (weight (j+1)^k*((1+1/y)^k-1)) :=
      mul_le_mul_of_nonneg_left lo (by positivity)
    _ = _ := by ring

private theorem weight_sum (k N : ℕ) (hk : 0 < k) :
    ∑ j ∈ range N, weight j^(k+1) ≤ 1 + 74/(k:ℝ) := by
  have tail (m : ℕ) : ∑ j ∈ range m, weight (j+1)^(k+1) ≤
      74/(k:ℝ) * (1-weight m^k) := by
    induction m with
    | zero => simp [weight]
    | succ m ih =>
      rw [sum_range_succ]
      linarith [weight_step k m hk]
  cases N with
  | zero => simp; positivity
  | succ m =>
    rw [sum_range_succ']
    have w : weight 0=1 := by norm_num [weight]
    rw [w,one_pow]
    have nn : 0 ≤ 74/(k:ℝ)*weight m^k := by unfold weight; positivity
    linarith [tail m]

private def prefixMultiplier (eps : ℕ → ℂ) (N : ℕ) : ℂ :=
  Complex.exp (∑ j ∈ range N, eps j)

private theorem multiplier_bound (eps : ℕ → ℂ)
    (he : ∀ j : ℕ, ‖eps j‖ ≤ (100/(37:ℝ)^2)*weight j^2) (N : ℕ) :
    ‖prefixMultiplier eps N‖ ≤ Real.exp 6 := by
  rw [prefixMultiplier,Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc
    (∑ j ∈ range N, eps j).re ≤ ‖∑ j ∈ range N, eps j‖ := Complex.re_le_norm _
    _ ≤ ∑ j ∈ range N, ‖eps j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range N, (100/(37:ℝ)^2)*weight j^2 := sum_le_sum fun j _ => he j
    _ = (100/(37:ℝ)^2)*∑ j ∈ range N, weight j^2 := (mul_sum ..).symm
    _ ≤ (100/(37:ℝ)^2)*(1+74/(1:ℝ)) :=
      mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_one] using weight_sum 1 N (by decide)) (by positivity)
    _ ≤ 6 := by norm_num

private theorem propagate (eps err diff : ℕ → ℂ)
    (he : ∀ j : ℕ, ‖eps j‖ ≤ (100/(37:ℝ)^2)*weight j^2)
    (hd : ∀ j : ℕ, ‖err j‖ ≤ 114*(5/(37:ℝ))^38*weight j^38)
    (rec : ∀ j : ℕ, diff j = Complex.exp (eps j)*diff (j+1) + err j)
    (hlim : Tendsto diff atTop (𝓝 0)) :
    ‖diff 0‖ ≤ 114*Real.exp 6*(5/(37:ℝ))^38*3 := by
  let term := fun j => prefixMultiplier eps j * err j
  have telescopes (N : ℕ) : diff 0 = prefixMultiplier eps N*diff N + ∑ j ∈ range N, term j := by
    induction N with
    | zero => simp [prefixMultiplier]
    | succ N ih =>
      conv_lhs => rw [ih]
      rw [rec N, sum_range_succ]
      have extend : prefixMultiplier eps (N+1) = prefixMultiplier eps N*Complex.exp (eps N) := by
        simp only [prefixMultiplier,sum_range_succ,Complex.exp_add]
      rw [extend]
      dsimp [term]; ring
  let C : ℝ := Real.exp 6 * (114*(5/(37:ℝ))^38)
  have term_bound (j : ℕ) : ‖term j‖ ≤ C*weight j^38 := by
    rw [show ‖term j‖ = ‖prefixMultiplier eps j‖ * ‖err j‖ by simp [term]]
    calc
      _ ≤ Real.exp 6 * (114*(5/(37:ℝ))^38*weight j^38) :=
        mul_le_mul (multiplier_bound eps he j) (hd j) (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by dsimp [C]; ring
  have finite (N : ℕ) : ‖diff 0‖ ≤ Real.exp 6*‖diff N‖ + C*3 := by
    calc
      _ = ‖prefixMultiplier eps N * diff N + ∑ j ∈ range N, term j‖ := congrArg norm (telescopes N)
      _ ≤ ‖prefixMultiplier eps N * diff N‖ + ‖∑ j ∈ range N, term j‖ := norm_add_le _ _
      _ ≤ Real.exp 6 * ‖diff N‖ + ∑ j ∈ range N, ‖term j‖ := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (multiplier_bound eps he N) (norm_nonneg _))
          (norm_sum_le _ _)
      _ ≤ Real.exp 6 * ‖diff N‖ + ∑ j ∈ range N, C*weight j^38 :=
        add_le_add_right (sum_le_sum fun j _ => term_bound j) _
      _ ≤ Real.exp 6 * ‖diff N‖ + C*3 := by
        rw [← mul_sum]
        have h := weight_sum 37 N (by decide)
        norm_num at h
        exact add_le_add_right (mul_le_mul_of_nonneg_left h (by dsimp [C]; positivity)) _
  have tend := ((hlim.norm).const_mul (Real.exp 6)).add_const (C*3)
  have H := ge_of_tendsto' tend finite
  simpa [C,mul_comm,mul_left_comm,mul_assoc] using H

/-- The half-plane estimate for the actual logarithmic orbit and certificate polynomial. -/
theorem orbit_bound (z : ℕ → ℂ) (V : ℂ → ℂ)
    (horbit : ∀ j : ℕ, z (j+1) = 2/Complex.log (1+2/z j))
    (hgrowth : ∀ j : ℕ, 37+(j:ℝ)/2 ≤ (z j).re)
    (heps : ∀ j : ℕ, ‖BellJet.epsilon (z j)⁻¹‖ ≤ 100 / ‖z j‖^2)
    (hdefect : ∀ j : ℕ, ‖BellJet.defect (z j)⁻¹‖ ≤ 114*(5*‖(z j)⁻¹‖)^38)
    (hV : ∀ j : ℕ, V (z j) = BellJet.multiplier (z j)⁻¹ * V (z (j+1)))
    (hVlim : Tendsto (fun j => V (z j)) atTop (𝓝 1))
    (hAlim : Tendsto (fun j => BellJet.eval BellInverse.coefficients (z j)⁻¹) atTop (𝓝 1)) :
    ‖V (z 0) - BellJet.eval BellInverse.coefficients (z 0)⁻¹‖ ≤
        114*Real.exp 6*(5/(37:ℝ))^38*3 := by
  have positive (j : ℕ) : 0 < 37+(j:ℝ)/2 := by positivity
  have growth (j : ℕ) := (hgrowth j).trans (Complex.re_le_norm (z j))
  have nz (j : ℕ) : z j ≠ 0 := norm_pos_iff.mp ((positive j).trans_le (growth j))
  have inv_bound (j : ℕ) : ‖(z j)⁻¹‖ ≤ weight j / 37 := by
    rw [norm_inv]
    calc
      ‖z j‖⁻¹ ≤ (37+(j:ℝ)/2)⁻¹ := inv_anti₀ (positive j) (growth j)
      _ = _ := by unfold weight; field_simp; ring
  have next (j : ℕ) : BellJet.pp (z j)⁻¹ = (z (j+1))⁻¹ := by
    rw [horbit]
    simp only [BellJet.pp,BellJet.Q,inv_div]
    rw [show 2*(z j)⁻¹=2/z j by rfl]
    field_simp [nz j]
  apply propagate (fun j => BellJet.epsilon (z j)⁻¹) (fun j => BellJet.defect (z j)⁻¹)
      (fun j => V (z j) - BellJet.eval BellInverse.coefficients (z j)⁻¹)
  · intro j
    calc
      _ ≤ 100*‖(z j)⁻¹‖^2 := by simpa [norm_inv,div_eq_mul_inv] using heps j
      _ ≤ 100*(weight j/37)^2 := by gcongr; exact inv_bound j
      _ = _ := by ring
  · intro j
    calc
      _ ≤ 114*(5*‖(z j)⁻¹‖)^38 := hdefect j
      _ ≤ 114*(5*(weight j/37))^38 := by gcongr; exact inv_bound j
      _ = _ := by ring
  · intro j
    rw [hV j, BellJet.defect, next]
    unfold BellJet.multiplier
    ring
  · simpa using hVlim.sub hAlim

#print axioms orbit_bound
end
end BellOrbit
