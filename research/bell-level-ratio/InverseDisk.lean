import InverseDefect

/-!
STATUS: PARTIAL. Uniform disk estimate for the inverse-iterate A261280 certificate.

The raw logarithmic quotient at zero uses Lean's totalized division. The bounds on the
closed disk give the coordinates their removable values there. The coefficient and local
Taylor certificates are imported from InverseDefect and InverseCapstone. A maximum-modulus
argument applied to the removable quotient by the appropriate power of the coordinate
transfers the boundary estimates to the entire closed disk. In particular the defect
satisfies the required bound 114(5‖u‖)^38, with a uniformly bounded analytic factor at zero.
The half-plane iteration and the integral linking it to the sequence are separate results.

Source: https://oeis.org/A261280
-/
namespace BellDisk
open BellJet BellInverse Complex Metric Topology Filter Asymptotics
noncomputable section

def d (u : ℂ) := ((Q u)⁻¹-1)/u - 1

theorem q_close {u : ℂ} (hu : u≠0) (h : ‖u‖≤1/5) : ‖Q u - 1‖ ≤ 1/3 := by
  have hz : 2*u≠0 := mul_ne_zero (by norm_num) hu
  have t : ‖2*u‖≤2/5 := by rw [norm_mul]; norm_num; linarith
  have t0 := norm_pos_iff.mpr hz
  have E := norm_log_one_add_sub_self_le (z := 2*u) (by linarith)
  have e : Q u - 1 = (log (1+2*u) - 2*u)/(2*u) := by unfold Q; field_simp
  rw [e,norm_div,div_le_iff₀ t0]
  have hi : (1-‖2*u‖)⁻¹≤5/3 := (inv_le_comm₀ (by linarith) (by norm_num)).2 (by norm_num; linarith)
  have prod := mul_le_mul_of_nonneg_left hi (sq_nonneg ‖2*u‖)
  nlinarith [mul_nonneg t0.le (sub_nonneg.mpr t)]

private theorem q_norm {u : ℂ} (hu : u≠0) (h : ‖u‖≤1/5) : 2/3 ≤ ‖Q u‖ ∧ ‖Q u‖ ≤ 4/3 := by
  have H := q_close hu h
  have A := norm_sub_norm_le (Q u) 1
  have B := norm_sub_norm_le (1:ℂ) (Q u)
  rw [norm_sub_rev] at B
  simp only [norm_one] at A B
  constructor <;> linarith

theorem inv_close {u : ℂ} (hu : u ≠ 0) (h : ‖u‖≤1/5) : ‖(Q u)⁻¹-1‖ ≤ 1/2 := by
  have low := (q_norm hu h).1
  have qp : 0 < ‖Q u‖ := by linarith
  have qne := norm_pos_iff.mp qp
  rw [show (Q u)⁻¹-1 = (1-Q u)/Q u by field_simp]
  rw [norm_div,div_le_iff₀ qp,norm_sub_rev]
  linarith [q_close hu h]

theorem logq_bound {u : ℂ} (hu : u ≠ 0) (h : ‖u‖≤1/5) : ‖log (Q u)‖ ≤ 1/2 := by
  have cq := q_close hu h
  have L := norm_log_one_add_half_le_self (z:=Q u-1) (by linarith)
  rw [add_sub_cancel] at L
  linarith

theorem d_sphere {u : ℂ} (h : ‖u‖=1/5) : ‖d u‖ ≤ 7/2 := by
  have nz := norm_pos_iff.mp (show 0<‖u‖ by linarith)
  have H := norm_sub_le (((Q u)⁻¹-1)/u) 1
  rw [norm_div,h,norm_one] at H
  unfold d
  linarith [inv_close nz h.le]

theorem epsilon_sphere {u : ℂ} (h : ‖u‖=1/5) : ‖epsilon u‖ ≤ 4 := by
  have nz := norm_pos_iff.mp (show 0<‖u‖ by linarith)
  have H := norm_sub_le (d u) (log (Q u)/3)
  rw [norm_div] at H
  norm_num at H
  change ‖d u - log (Q u)/3‖ ≤ _
  linarith [d_sphere h,logq_bound nz h.le]

theorem poly_bound {u : ℂ} (hu : ‖u‖ ≤ 4/15) : ‖eval coefficients u‖ ≤ 2 := by
  have cert : (List.range 37).map coefficient = coefficients := by decide +kernel
  rw [←cert,eval_range]
  apply (norm_sum_le _ _).trans
  have e := Rat.cast_lt (K:=ℝ) |>.mpr coefficient_norm
  push_cast at e
  apply le_trans _ e.le
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,norm_pow,norm_ratCast]
  gcongr

theorem defect_sphere {u : ℂ} (h : ‖u‖=1/5) : ‖defect u‖ ≤ 114 := by
  have nz := norm_pos_iff.mp (show 0<‖u‖ by linarith)
  have hp : ‖pp u‖≤4/15 := by
    rw [pp,norm_mul,h]
    linarith [(q_norm nz h.le).2]
  have ee : ‖multiplier u‖ ≤ Real.exp 4 := by
    rw [multiplier,Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((epsilon u).re_le_norm.trans (epsilon_sphere h))
  have e4 : Real.exp 4 < 56 := by
    rw [show (4:ℝ)=(4:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    have L := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide : 4≠0)
    exact L.trans (by norm_num)
  have H := norm_sub_le (multiplier u*eval coefficients (pp u)) (eval coefficients u)
  rw [norm_mul] at H
  have E := mul_le_mul (ee.trans e4.le) (poly_bound hp) (norm_nonneg _) (by norm_num)
  unfold defect
  linarith [poly_bound (u:=u) (by linarith)]
end
end BellDisk

namespace BellDisk
open BellJet BellInverse Complex Metric Topology Filter Asymptotics Set
noncomputable section

/-- Apply the maximum-modulus principle after removing the prescribed zero at the center. -/
theorem disk_growth {f : ℂ → ℂ} {n : ℕ} (hn : 0<n) (hf : Small n f)
    (hd : ∀ u : ℂ, u ≠ 0 → ‖u‖ ≤ 1/5 → DifferentiableAt ℂ f u)
    {M : ℝ} (hs : ∀ u : ℂ, ‖u‖=1/5 → ‖f u‖≤M)
    {u : ℂ} (hu : u≠0) (hu' : ‖u‖≤1/5) : ‖f u‖ ≤ M*(5*‖u‖)^n := by
  let F (z : ℂ) := f z/z^n
  let g := Function.update F 0 (limUnder (𝓝[≠] 0) F)
  have hdF {z : ℂ} (hz : z≠0) (hz' : ‖z‖≤1/5) : DifferentiableAt ℂ F z :=
    (hd z hz hz').div (by fun_prop) (pow_ne_zero _ hz)
  have hN : closedBall (0:ℂ) (1/5) ∈ 𝓝[≠] 0 :=
    nhdsWithin_le_nhds (closedBall_mem_nhds _ (by norm_num))
  have fder : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ F z := by
    filter_upwards [self_mem_nhdsWithin,hN] with z hz hz'
    exact hdF hz (by simpa [mem_closedBall, dist_zero_right] using hz')
  have fbd : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0:ℂ)) (fun z => ‖F z - F 0‖) := by
    simpa only [F,zero_pow hn.ne',div_zero,sub_zero] using div_isBoundedUnder_of_isBigO hf
  have hc : ContinuousAt g 0 := continuousAt_update_same.mpr
    (tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under fder fbd)
  have geq {z : ℂ} (hz : z≠0) : g =ᶠ[𝓝 z] F := by
    filter_upwards [eventually_ne_nhds hz] with y hy
    exact Function.update_of_ne hy _ _
  have hga := analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt (f := g) ?_ hc
  · have gder : DifferentiableOn ℂ g (closedBall 0 (1/5)) := by
      intro z hz
      by_cases hz' : z=0
      · subst z; exact hga.differentiableAt.differentiableWithinAt
      · apply DifferentiableAt.differentiableWithinAt
        apply (hdF hz' (by simpa [mem_closedBall,dist_zero_right] using hz)).congr_of_eventuallyEq (geq hz')
    have bnd : ∀ z ∈ frontier (ball (0:ℂ) (1/5)), ‖g z‖ ≤ M/(1/5)^n := by
      intro z hz
      have hsph := frontier_ball_subset_sphere hz
      have hnorm : ‖z‖=1/5 := by simpa [mem_sphere,dist_zero_right] using hsph
      have zp := norm_pos_iff.mp (show 0<‖z‖ by linarith)
      rw [show g z=F z from Function.update_of_ne zp _ _,show F z = f z/z^n from rfl,norm_div,norm_pow,hnorm]
      exact div_le_div_of_nonneg_right (hs z hnorm) (by positivity)
    have hl : u ∈ closure (ball (0:ℂ) (1/5)) := by
      rw [closure_ball _ (by norm_num)]
      simpa [mem_closedBall,dist_zero_right] using hu'
    have main := norm_le_of_forall_mem_frontier_norm_le isBounded_ball (gder.diffContOnCl_ball Subset.rfl) bnd hl
    rw [show g u = F u from Function.update_of_ne hu _ _, show F u = f u/u^n from rfl, norm_div,norm_pow] at main
    have hp := (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hu) n)).mp main
    simpa [div_eq_mul_inv,mul_pow,mul_assoc] using hp
  · filter_upwards [fder,self_mem_nhdsWithin] with z hz hz'
    exact hz.congr_of_eventuallyEq (geq hz')

private theorem eval_first {s : List ℚ} {n : ℕ} (hz : s.take n=List.replicate n 0) :
    Small n (fun z : ℂ => eval s z) := by
  have zeros (k : ℕ) (z : ℂ) : eval (List.replicate k 0) z = 0 := by
    induction k with | zero => rfl | succ k ih => simp [List.replicate_succ,ih]
  have h := small_mul_bdd (isBigO_refl (fun z : ℂ => z^n) (𝓝[≠] 0)) (eval_bdd (s.drop n))
  apply h.congr_left
  intro z
  simpa [hz,zeros] using (eval_split s z n).symm

private theorem small_jet {f : ℂ → ℂ} {s : List ℚ} {n : ℕ} (hn : n < 38)
    (h : Approximates 38 f s) (zs : s.take n = List.replicate n 0) : Small n f := by
  have weak : Small n (fun z => f z - eval s z) :=
    h.trans ((isLittleO_pow_pow hn).isBigO.mono nhdsWithin_le_nhds)
  simpa only [sub_add_cancel] using weak.add (eval_first zs)

private theorem ep_small : Small 2 epsilon :=
  small_jet (by decide) epsilon_approx (by decide +kernel)

private theorem d_small : Small 1 d := by
  have e : Small 1 epsilon := ep_small.trans ((isLittleO_pow_pow (by decide : 1<2)).isBigO.mono nhdsWithin_le_nhds)
  have l : Small 1 (fun z => log (Q z)) :=
    small_jet (by decide) logQ_approx (by decide +kernel)
  apply (e.add (l.const_mul_left ((3:ℂ)⁻¹))).congr_left
  intro z
  simp [epsilon,d,div_eq_mul_inv,mul_comm]

private theorem diff_inputs {u : ℂ} (hu : u≠0) (h : ‖u‖≤1/5) :
    DifferentiableAt ℂ d u ∧ DifferentiableAt ℂ epsilon u ∧ DifferentiableAt ℂ pp u := by
  have hz : ‖2*u‖<1 := by rw [norm_mul]; norm_num; linarith
  have L := mem_slitPlane_of_norm_lt_one hz
  have qd : DifferentiableAt ℂ Q u := by
    exact ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 1+2*z) u).clog L).div
      (by fun_prop) (mul_ne_zero (by norm_num) hu)
  have qs : Q u ∈ slitPlane := by
    have b : ‖Q u-1‖<1 := by linarith [q_close hu h]
    simpa using mem_slitPlane_of_norm_lt_one b
  have dd : DifferentiableAt ℂ d u :=
    (((qd.inv (slitPlane_ne_zero qs)).sub_const 1).div differentiableAt_id hu).sub_const 1
  exact ⟨dd, dd.sub ((qd.clog qs).div_const 3), differentiableAt_id.mul qd⟩

theorem d_disk {u : ℂ} (hu : u≠0) (h : ‖u‖≤1/5) : ‖d u‖≤(35/2)*‖u‖ := by
  have E := disk_growth (by decide : 0<1) d_small (fun _ h h' => (diff_inputs h h').1)
    (fun _ hz => d_sphere hz) hu h
  norm_num at E
  linarith

theorem epsilon_disk {u : ℂ} (hu : u≠0) (h : ‖u‖≤1/5) : ‖epsilon u‖≤100*‖u‖^2 := by
  have E := disk_growth (by decide : 0<2) ep_small (fun _ h h' => (diff_inputs h h').2.1)
    (fun _ hz => epsilon_sphere hz) hu h
  nlinarith

private theorem diff_poly (s : List ℚ) : Differentiable ℂ (eval s : ℂ → ℂ) := by
  induction s with
  | nil => exact differentiable_const _
  | cons a s ih => exact (differentiable_const _).add (differentiable_id.mul ih)

theorem defect_disk {u : ℂ} (h : ‖u‖≤1/5) : ‖regularDefect u‖≤114*(5*‖u‖)^38 := by
  by_cases hz : u=0
  · subst u; simp [regularDefect]
  · rw [regularDefect,Function.update_of_ne hz]
    apply disk_growth (by decide) actual_defect _ (fun _ hh => defect_sphere hh) hz h
    intro z hz' hz''
    obtain ⟨_,ed,pd⟩ := diff_inputs hz' hz''
    exact (ed.cexp.mul ((diff_poly _).differentiableAt.comp z pd)).sub (diff_poly _ _)

def regularQ := Function.update Q 0 1
def regularD := Function.update d 0 0
def regularEpsilon := Function.update epsilon 0 0

/-- Bounds at all points of the closed disk, using the removable central values. -/
theorem closed_disk {u : ℂ} (h : ‖u‖ ≤ 1/5) :
    ‖regularQ u-1‖ ≤ 1/3 ∧ ‖regularD u‖ ≤ (35/2)*‖u‖ ∧
    ‖regularEpsilon u‖ ≤ 100*‖u‖^2 ∧ ‖regularDefect u‖ ≤ 114*(5*‖u‖)^38 := by
  by_cases hz : u=0
  · subst u; norm_num [regularQ,regularD,regularEpsilon,regularDefect]
  · simpa [regularQ,regularD,regularEpsilon,hz] using
      And.intro (q_close hz h) ⟨d_disk hz h,epsilon_disk hz h,defect_disk h⟩

/-- The same analytic factor used in the local proof is uniformly bounded through the center. -/
theorem bounded_factor : ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
    (∀ u, regularDefect u = u^38*G u) ∧
    ∀ u : ℂ, ‖u‖ ≤ 1/5 → ‖G u‖ ≤ 114*5^38 := by
  obtain ⟨G,hG,hfg⟩ := analytic_factor
  have punct (u : ℂ) (hu : u≠0) (hs : ‖u‖≤1/5) : ‖G u‖ ≤ 114*5^38 := by
    have H := defect_disk hs
    rw [hfg u,norm_mul,norm_pow,mul_pow] at H
    apply le_of_mul_le_mul_left (a := ‖u‖^38) _ (pow_pos (norm_pos_iff.mpr hu) _)
    linarith
  refine ⟨G,hG,hfg,fun u hs => ?_⟩
  by_cases hu : u=0
  · subst u
    apply le_of_tendsto (hG.continuousAt.tendsto.norm.mono_left (show (𝓝[≠] (0:ℂ)) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    have H : closedBall (0:ℂ) (1/5) ∈ 𝓝[≠] 0 := nhdsWithin_le_nhds (closedBall_mem_nhds _ (by norm_num))
    filter_upwards [self_mem_nhdsWithin,H] with u hu h
    exact punct u hu (by simpa [mem_closedBall,dist_zero_right] using h)
  · exact punct u hu hs

#print axioms closed_disk
#print axioms bounded_factor
end
end BellDisk
