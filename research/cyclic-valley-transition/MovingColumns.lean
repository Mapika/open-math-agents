import OMAStatements.S_oeis_a263789

/-!
# A finite-window transition for the cyclic-valley coefficient formula

This module proves convergence of the explicit finite alternating sum to
exp(-2t) for every feasible moving column with m exp(-m/k) tending to a
finite t. It includes t=0 and bounded columns. Vandermonde's identity
sandwiches the mixed binomial coefficients. Exponential bounds control
the finite powers, and a factorial majorant permits passage to the limit.

The transfer to the actual cyclic-valley statistic uses a separate
hypothesis identifying the finite sum. The derivation of that identification
from Howroyd's rotation formula and Stembridge's peak-polynomial identity is
in the companion manuscript. Kotěšovec posed the fixed-column conjecture
in OEIS A263789, and Canfield and Wilf studied alternating runs.
-/


namespace CyclicValleys
open Finset
/-- Coefficient of (1+z)^A (1-z)^(-B). -/
def mixed (A B l : ℕ) : ℕ :=
  ∑ p ∈ antidiagonal l, A.choose p.1 * B.multichoose p.2
theorem mixed_zero (A B : ℕ) : mixed A B 0 = 1 := by simp [mixed]
theorem mixed_lower (A B l : ℕ) : (A+B).choose l ≤ mixed A B l := by
  rw [Nat.add_choose_eq, mixed]
  apply sum_le_sum
  intro p hp
  gcongr
  rcases p with ⟨i,j⟩
  cases j with
  | zero => simp
  | succ j => rw [Nat.multichoose_eq]; exact Nat.choose_le_choose _ (by simp)
theorem mixed_upper (A B l : ℕ) : mixed A B l ≤ (A+B+l).choose l := by
  rw [Nat.add_assoc,Nat.add_choose_eq,mixed]
  apply sum_le_sum
  intro p hp
  gcongr
  rw [Nat.multichoose_eq]
  apply Nat.choose_le_choose
  have h := mem_antidiagonal.mp hp
  omega
noncomputable def amplitude (m k : ℕ) : ℝ := m * Real.exp (-(m:ℝ)/k)
noncomputable def term (m k l : ℕ) : ℝ :=
  if l<k then (mixed (m+2) (m+2-2*k) l:ℝ)*(1-(l:ℝ)/k)^m else 0
end CyclicValleys

namespace CyclicValleys
open Real
noncomputable def fade (m k : ℕ) : ℝ := Real.exp (-(m:ℝ)/k)
theorem amp_eq (m k : ℕ) : amplitude m k = (m:ℝ)*fade m k := rfl
theorem factor_exp (m k l : ℕ) : (fade m k)^l = Real.exp (-((m:ℝ)*((l:ℝ)/k))) := by
  rw [fade, ← Real.exp_nat_mul]; congr 1; ring
private theorem damp_compare (x : ℝ) (hx : x<1) (m : ℕ) :
    Real.exp (-((m:ℝ)*x)) * Real.exp (-((m:ℝ)*x^2/(1-x))) ≤ (1-x)^m ∧
    (1-x)^m ≤ Real.exp (-((m:ℝ)*x)) := by
  have hp : 0<1-x := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hp
  have hl : -x + -(x^2/(1-x)) ≤ Real.log (1-x) := by
    calc
      _ = 1-(1-x)⁻¹ := by field_simp; ring
      _ ≤ _ := hlog
  have low : Real.exp (-x + -(x^2/(1-x))) ≤ 1-x := (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log hp)
  have hi : 1-x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  constructor
  · have h := pow_le_pow_left₀ (Real.exp_pos _).le low m
    rw [←Real.exp_nat_mul] at h
    rw [←Real.exp_add]
    rw [show -((m:ℝ)*x) + -((m:ℝ)*x^2/(1-x)) = (m:ℝ)*(-x + -(x^2/(1-x))) by ring]
    exact h
  · have h := pow_le_pow_left₀ hp.le hi m
    rw [←Real.exp_nat_mul] at h
    simpa only [mul_neg] using h
noncomputable def correction (m k l : ℕ) : ℝ :=
  Real.exp (-((m:ℝ)*((l:ℝ)/k)^2/(1-(l:ℝ)/k)))
def colors (m k : ℕ) := (m+2)+(m+2-2*k)
theorem term_nonneg (m k l : ℕ) : 0≤term m k l := by
  unfold term
  split_ifs with h
  · have h0 : (0:ℝ)<k := by exact_mod_cast (Nat.zero_lt_of_lt h)
    have hv : (l:ℝ)/k < 1 := (div_lt_one h0).mpr (by exact_mod_cast h)
    positivity
  · rfl
theorem term_bounds {m k l : ℕ} (h : l<k) :
    (((colors m k + 1 - l : ℕ):ℝ)*fade m k)^l / l.factorial * correction m k l ≤ term m k l ∧
    term m k l ≤ (((colors m k + l : ℕ):ℝ)*fade m k)^l / l.factorial := by
  let N := colors m k
  let M := mixed (m+2) (m+2-2*k) l
  have h0 : (0:ℝ)<k := by exact_mod_cast (Nat.zero_lt_of_lt h)
  have hv : (l:ℝ)/k<1 := (div_lt_one h0).mpr (by exact_mod_cast h)
  have d := damp_compare ((l:ℝ)/k) hv m
  rw [←factor_exp m k l] at d
  have d0 : 0 ≤ (fade m k)^l * correction m k l := by unfold fade correction; positivity
  have L : ((N+1-l : ℕ):ℝ)^l / l.factorial ≤ M :=
    (Nat.pow_le_choose l N).trans (by exact_mod_cast mixed_lower (m+2) (m+2-2*k) l)
  have U : (M:ℝ) ≤ ((N+l : ℕ):ℝ)^l / l.factorial :=
    (show (M:ℝ) ≤ ((N+l).choose l:ℝ) by exact_mod_cast mixed_upper (m+2) (m+2-2*k) l).trans (Nat.choose_le_pow_div _ _)
  rw [term,if_pos h]
  constructor
  · have hh := mul_le_mul L d.1 d0 (by positivity : (0:ℝ)≤M)
    change (((N + 1 - l : ℕ):ℝ)*fade m k)^l / l.factorial * correction m k l ≤ _
    rw [mul_pow]
    apply le_trans _ hh
    unfold correction; apply le_of_eq; ring
  · have hh := mul_le_mul U d.2 (pow_nonneg (by linarith : 0≤1-(l:ℝ)/k) _) (by positivity)
    change _ ≤ (((N+l:ℕ):ℝ)*fade m k)^l/l.factorial
    rw [mul_pow]
    apply le_trans hh
    apply le_of_eq; ring
end CyclicValleys

namespace CyclicValleys
open Filter Topology Real
theorem fade_lim {k : ℕ→ℕ} {t:ℝ}
    (h : Tendsto (fun m => amplitude m (k m)) atTop (𝓝 t)) :
    Tendsto (fun m:ℕ => exp (-(m:ℝ)/(k m))) atTop (𝓝 0) := by
  apply (h.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  dsimp [amplitude]
  field_simp
theorem distance_lim {k : ℕ→ℕ} {t:ℝ}
    (h : Tendsto (fun m => amplitude m (k m)) atTop (𝓝 t)) :
    Tendsto (fun m:ℕ => (m:ℝ)/(k m)) atTop atTop := by
  have ht := Real.tendsto_exp_comp_nhds_zero.mp (fade_lim h)
  simpa only [Function.comp_def, neg_div,neg_neg] using tendsto_neg_atBot_atTop.comp ht
theorem ratio_lim {k : ℕ→ℕ} {t:ℝ}
    (h : Tendsto (fun m => amplitude m (k m)) atTop (𝓝 t)) :
    Tendsto (fun m:ℕ => (k m:ℝ)/m) atTop (𝓝 0) := by
  simpa only [Function.comp_def,inv_div] using
    (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (distance_lim h)
theorem curvature_lim {k : ℕ→ℕ} {t:ℝ} (ht : t≠0)
    (h : Tendsto (fun m => amplitude m (k m)) atTop (𝓝 t)) :
    Tendsto (fun m:ℕ => (m:ℝ)/(k m:ℝ)^2) atTop (𝓝 0) := by
  have q := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (distance_lim h)).div h ht
  rw [zero_div] at q
  apply q.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ), (distance_lim h).eventually_gt_atTop (0:ℝ)] with m hm hk
  have kn : (k m:ℝ)≠0 := by intro hh; simp [hh] at hk
  have mn : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  dsimp [amplitude,Function.comp_def]
  rw [neg_div];field_simp
end CyclicValleys

namespace CyclicValleys
open Filter Topology Real Finset
/-- Feasibility for a column of the (m+1)-letter cyclic-valley triangle. -/
def Feasible (k:ℕ→ℕ) := ∀ᶠ m in atTop, 0<k m ∧ 2*k m ≤ m+1
theorem color_lim {k : ℕ→ℕ} {t:ℝ} (hk : Feasible k)
    (h : Tendsto (fun m => amplitude m (k m)) atTop (𝓝 t)) :
    Tendsto (fun m:ℕ => (colors m (k m):ℝ) * fade m (k m)) atTop (𝓝 (2*t)) := by
  have f : Tendsto (fun m:ℕ=>fade m (k m)) atTop (𝓝 0) := fade_lim h
  have hh := (((h.const_mul 2).add (f.const_mul 4)).sub ((h.mul (ratio_lim h)).const_mul 2))
  simp only [mul_zero, add_zero, sub_zero] at hh
  apply hh.congr'
  filter_upwards [hk,eventually_gt_atTop (0:ℕ)] with m hm mp
  dsimp only [colors]
  rw [Nat.cast_add,Nat.cast_sub (by omega : 2*k m ≤ m+2)]
  push_cast
  dsimp [amplitude,fade]
  field_simp
  ring
theorem per_term {k : ℕ→ℕ} {t:ℝ} (hk : Feasible k)
    (h : Tendsto (fun m => amplitude m (k m)) atTop (𝓝 t)) (l : ℕ) :
    Tendsto (fun m => term m (k m) l) atTop (𝓝 ((2*t)^l/l.factorial)) := by
  have f : Tendsto (fun m:ℕ=>fade m (k m)) atTop (𝓝 0) := fade_lim h
  have c := color_lim hk h
  have upperbase : Tendsto (fun m => ((colors m (k m)+l:ℕ):ℝ)*fade m (k m)) atTop (𝓝 (2*t)) := by
    simpa only [Nat.cast_add,add_mul,mul_zero,add_zero] using c.add (f.const_mul (l:ℝ))
  have U := (upperbase.pow l).div_const (l.factorial:ℝ)
  by_cases hl : l=0
  · subst l; apply tendsto_const_nhds.congr'
    filter_upwards [hk] with m hm
    simp [term,hm.1,mixed_zero]
  by_cases ht : t=0
  · subst t
    simp only [mul_zero,zero_pow hl,zero_div] at U ⊢
    apply squeeze_zero' (Eventually.of_forall fun m => term_nonneg m (k m) l) _ U
    apply Eventually.of_forall
    intro m
    by_cases hm : l < k m
    · exact (term_bounds (m:=m) hm).2
    · rw [term,if_neg hm]; unfold fade; positivity
  have cur := curvature_lim ht h
  have ik : Tendsto (fun m => (1:ℝ)/(k m)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun m => by positivity) _ cur
    filter_upwards [hk] with m hm
    have kp : (0:ℝ)<k m := by exact_mod_cast hm.1
    have km : (k m:ℝ) ≤ m := by exact_mod_cast (show k m  ≤  m by omega)
    apply (div_le_div_iff₀ kp (sq_pos_of_pos kp)).mpr
    nlinarith [mul_le_mul_of_nonneg_right km kp.le]
  have x : Tendsto (fun m => (l:ℝ)/(k m)) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_one_div] using ik.const_mul (l:ℝ)
  have less : ∀ᶠ m in atTop, l<k m := by
    filter_upwards [hk, x.eventually_lt_const (by norm_num : (0:ℝ)<1)] with m hm h1
    exact_mod_cast (div_lt_one (by exact_mod_cast hm.1 : (0:ℝ)<k m)).mp h1
  have cor : Tendsto (fun m => correction m (k m) l) atTop (𝓝 1) := by
    have num := cur.const_mul ((l:ℝ)^2)
    have den := (tendsto_const_nhds (x:=(1:ℝ))).sub x
    have z := ((num.div den (by norm_num : (1:ℝ)-0≠0)).neg).exp
    rw [←Real.exp_eq_exp_ℝ] at z
    simp only [mul_zero,sub_zero,zero_div,neg_zero,exp_zero] at z
    apply z.congr'
    apply Eventually.of_forall
    intro m
    change Real.exp (-((l:ℝ)^2*((m:ℝ)/(k m:ℝ)^2)/(1-(l:ℝ)/k m))) = correction m (k m) l
    unfold correction
    apply congrArg Real.exp
    ring
  have lowerbase : Tendsto (fun m => ((colors m (k m)+1-l:ℕ):ℝ)*fade m (k m)) atTop (𝓝 (2*t)) := by
    have z := (c.add f).sub (f.const_mul (l:ℝ))
    simp only [add_zero,mul_zero,sub_zero] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop l] with m hm
    rw [Nat.cast_sub (by dsimp [colors]; omega : l  ≤  colors m (k m)+1)]
    push_cast
    ring
  have L := (((lowerbase.pow l).div_const (l.factorial:ℝ)).mul cor)
  rw [mul_one] at L
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' L U
    (less.mono fun _ hh => (term_bounds hh).1) (less.mono fun _ hh => (term_bounds hh).2)
end CyclicValleys

namespace CyclicValleys
open Filter Topology Real Finset
noncomputable def finiteRatio (m k : ℕ) : ℝ :=
  ∑ l ∈ range k, (-1:ℝ)^l * term m k l
theorem uniform_majorant {k : ℕ→ℕ} {t:ℝ} (hk : Feasible k)
    (h : Tendsto (fun m => amplitude m (k m)) atTop (𝓝 t)) :
    ∃ D : ℝ, ∀ᶠ m in atTop, ∀ l, ‖(-1:ℝ)^l*term m (k m) l‖ ≤ D^l/l.factorial := by
  let D := 3*(max t 0+1)
  have dp : 0<D := by dsimp [D]; linarith [le_max_right t 0]
  refine ⟨D,?_⟩
  filter_upwards [hk,eventually_ge_atTop 4,h.eventually_lt_const (by linarith [le_max_left t 0] : t < max t 0+1)] with m hm hm4 ht
  intro l
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (term_nonneg m (k m) l)]
  by_cases hl : l<k m
  · apply (term_bounds (m:=m) hl).2.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by unfold fade; positivity)
    have bound : colors m (k m)+l ≤ 3*m := by dsimp [colors];omega
    have br : ((colors m (k m)+l:ℕ):ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast bound
    calc
      _ ≤ (3*(m:ℝ)) * fade m (k m) := mul_le_mul_of_nonneg_right br (Real.exp_pos _).le
      _ = 3*amplitude m (k m) := by rw [amp_eq];ring
      _ ≤ D := by dsimp [D];linarith
  · rw [term,if_neg hl]; positivity
/-- The critical-window law for the explicit finite alternating formula,
including arbitrary feasible columns in the t=0 window. -/
theorem transition {k : ℕ→ℕ} {t:ℝ} (hk : Feasible k)
    (h : Tendsto (fun m => amplitude m (k m)) atTop (𝓝 t)) :
    Tendsto (fun m => finiteRatio m (k m)) atTop (𝓝 (exp (-2*t))) := by
  obtain ⟨D,hD⟩ := uniform_majorant hk h
  have pt (l : ℕ) : Tendsto (fun m => (-1:ℝ)^l * term m (k m) l) atTop
      (𝓝 ((-2*t)^l/l.factorial)) := by
    have hh := (per_term hk h l).const_mul ((-1:ℝ)^l)
    convert hh using 2
    rw [←mul_div_assoc,←mul_pow];congr 2;ring
  have H := tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial D) pt hD
  rw [show (∑' (l:ℕ), (-2*t)^l/l.factorial) = Real.exp (-2*t) by rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]] at H
  apply H.congr'
  apply Eventually.of_forall
  intro m
  exact tsum_eq_sum (s:=range (k m)) (fun l hl => by
    change (-1:ℝ)^l*term m (k m) l=0
    rw [term,if_neg (fun hh => hl (mem_range.mpr hh)),mul_zero])
end CyclicValleys

namespace CyclicValleys
open Filter Topology Real
theorem amplitude_log {m k : ℕ} (hm : 0 < m) :
    amplitude m k = exp (-((m:ℝ)/k-log m)) := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  rw [show -((m:ℝ)/k-log m) = log m + (-(m:ℝ)/k) by ring, exp_add, exp_log pos]
  rfl
theorem critical_window {k : ℕ→ℕ} {c : ℝ} (hk : Feasible k)
    (h : Tendsto (fun m : ℕ => (m:ℝ)/k m-log m) atTop (𝓝 c)) :
    Tendsto (fun m=>finiteRatio m (k m)) atTop (𝓝 (exp (-2*exp (-c)))) := by
  apply transition hk
  apply (Real.continuous_exp.continuousAt.tendsto.comp h.neg).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact (amplitude_log hm).symm
theorem subcritical {k : ℕ→ℕ} (hk : Feasible k)
    (h : Tendsto (fun m : ℕ => (m:ℝ)/k m-log m) atTop atTop) :
    Tendsto (fun m => finiteRatio m (k m)) atTop (𝓝 1) := by
  have he := Real.tendsto_exp_comp_nhds_zero.mpr (tendsto_neg_atTop_atBot.comp h)
  have ht : Tendsto (fun m=>amplitude m (k m)) atTop (𝓝 0) := he.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact (amplitude_log hm).symm)
  simpa using transition hk ht
noncomputable def sourceRatio (m k : ℕ) : ℝ :=
  (OMA.S_oeis_a263789.T (m+1) k : ℝ) /
    (((m:ℝ)+1) * (2:ℝ)^((m:ℤ)+1-2*(k:ℤ)) * (k:ℝ)^m)
/-- Transfer to the registered cyclic statistic, assuming its exact finite formula. -/
theorem source_transition {k : ℕ→ℕ} {t:ℝ} (hk : Feasible k)
    (formula : ∀ᶠ m in atTop, sourceRatio m (k m) = finiteRatio m (k m))
    (h : Tendsto (fun m=>amplitude m (k m)) atTop (𝓝 t)) :
    Tendsto (fun m => sourceRatio m (k m)) atTop (𝓝 (exp (-2*t))) :=
  (transition hk h).congr' (formula.mono fun _ hh => hh.symm)
end CyclicValleys
