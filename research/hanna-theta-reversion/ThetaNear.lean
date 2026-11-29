import Mathlib

/-!
# Holomorphic inversion at the Jacobi cusp in OEIS A393880

Poisson summation converts the alternating theta series at q=exp(-π²/(4v))
to its dual exponential sum for Re v>0. Uniform tail and derivative bounds on
Re v≥3/4 give an analytic inverse of the logarithmic cusp equation. The
resulting near branch solves the literal power-series equation and is
holomorphic for |w|<0.84 on the principal slit, where w=1-2x-2x².
-/

namespace HannaModular
open Complex Filter Topology
noncomputable section

def alternate (q : ℂ) : ℂ := 2*(∑' j : ℕ,(-1:ℂ)^j*q^(j^2))-1
def cuspError (v : ℂ) : ℂ := ∑' j : ℕ, Complex.exp (-4*v*(j+1)*(j+2))
def nome (v : ℂ) : ℂ := Complex.exp (-(Real.pi:ℂ)^2/(4*v))

private theorem pair_int {g : ℤ→ℂ} {A B : ℕ→ℂ}
    (hA : ∀ j : ℕ, g j = A j) (hB : ∀ j : ℕ, g (-(j+1)) = B j)
    (sA : Summable A) (sB : Summable B) :
    ∑' j, g j = (∑' j, A j)+(∑' j,B j) := by
  have a : Summable (fun n : ℕ=>g n) := by simpa only [hA] using sA
  have b : Summable (fun n : ℕ=>g (-(n+1))) := by simpa only [hB] using sB
  rw [←tsum_nat_add_neg_add_one (Summable.of_nat_of_neg_add_one a b)]
  simp only [hA,hB,sA.tsum_add sB]

private theorem norm_nome_lt (v : ℂ) (h : 0<v.re) : ‖nome v‖<1 := by
  have hv : v≠0 := by rintro rfl; simp at h
  rw [nome,Complex.norm_exp,Real.exp_lt_one_iff]
  have e : -(Real.pi:ℂ)^2/(4*v)= -((Real.pi^2/4:ℝ):ℂ)*v⁻¹ := by push_cast; ring
  rw [e,neg_mul,neg_re,Complex.re_ofReal_mul,Complex.inv_re]
  exact neg_lt_zero.mpr (mul_pos (by positivity) (div_pos h (Complex.normSq_pos.mpr hv)))

private theorem alt_sum {v : ℂ} (h : 0<v.re) :
    Summable (fun j:ℕ=>(-1:ℂ)^j*(nome v)^(j^2)) := by
  apply Summable.of_norm_bounded (g:=fun j:ℕ=>‖nome v‖^j)
    (summable_geometric_of_lt_one (norm_nonneg _) (norm_nome_lt v h))
  intro j
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_mul,one_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) (norm_nome_lt v h).le (Nat.le_self_pow (by decide) _)

private theorem cusp_sum {v : ℂ} (h : 0<v.re) :
    Summable (fun j:ℕ=>Complex.exp (-v*(2*j+1)^2)) := by
  have r : Real.exp (-v.re)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  apply Summable.of_norm_bounded (g:=fun j:ℕ=>Real.exp (-v.re)^j)
    (summable_geometric_of_lt_one (Real.exp_nonneg _) r)
  intro j
  rw [Complex.norm_exp,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have e : (-(v:ℂ)*(2*(j:ℂ)+1)^2).re= -v.re*(2*(j:ℝ)+1)^2 := by
    convert Complex.re_mul_ofReal (-v) ((2*(j:ℝ)+1)^2) using 1 <;> push_cast <;> simp
  rw [e]
  have J : (j:ℝ) ≤ (2*j+1)^2 := by nlinarith [sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]
  nlinarith [mul_nonneg (sub_nonneg.mpr J) h.le]

/-- With |q|<1 the modular theta value equals the quadratic input precisely
when q solves the registered theta reversion equation. -/
theorem alternate_eq_iff (q x : ℂ) (hq : ‖q‖ < 1) :
    alternate q = 1-2*x-2*x^2 ↔
      q=x+x^2+∑' j : ℕ,(-1:ℂ)^j*q^((j+2)^2) := by
  let g := fun j : ℕ => (-1:ℂ)^j*q^(j^2)
  have sg : Summable g := by
    apply Summable.of_norm_bounded (g:=fun j:ℕ=>‖q‖^j)
      (summable_geometric_of_lt_one (norm_nonneg _) hq)
    intro j
    simp only [g,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_self_pow (by decide) _)
  have e (j : ℕ) : g (j+2)=(-1:ℂ)^j*q^((j+2)^2) := by simp [g,pow_add]
  have h := (sg.sum_add_tsum_nat_add 2)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  simp only [e] at h
  change 2*(∑' j,g j)-1=_ ↔ _
  have g0 : g 0=1 := by simp [g]
  have g1 : g 1= -q := by simp [g]
  rw [g0,g1] at h
  constructor
  · intro h0; linear_combination -(h0+2*h)/2
  · intro h0; linear_combination -2*(h0+h)

/-- Jacobi inversion of the exact alternating unilateral series, with its complete dual tail. -/
theorem modular (v : ℂ) (hv : 0<v.re) :
    alternate (nome v) = (2/(((Real.pi:ℂ)/(4*v))^(1/2:ℂ)))*Complex.exp (-v)*(1+cuspError v) := by
  have v0 : v≠0 := by rintro rfl; simp at hv
  have pp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  let a : ℂ := (Real.pi:ℂ)/(4*v)
  have ha : 0<a.re := by
    rw [show a=((Real.pi/4:ℝ):ℂ)*v⁻¹ by dsimp [a]; push_cast; ring, Complex.re_ofReal_mul,Complex.inv_re]
    exact mul_pos (by positivity) (div_pos hv (Complex.normSq_pos.mpr v0))
  let g := fun j : ℕ => (-1:ℂ)^j*(nome v)^(j^2)
  have sg : Summable g := alt_sum hv
  have G (j : ℕ) : Complex.exp (-Real.pi*a*(j:ℂ)^2 + 2*Real.pi*(-Complex.I/2)*j)=g j := by
    rw [show -Real.pi*a*(j:ℂ)^2+2*Real.pi*(-Complex.I/2)*j=
      (j:ℂ)*(-(Real.pi:ℂ)*Complex.I)+((j^2:ℕ):ℂ)*(-(Real.pi:ℂ)^2/(4*v)) by dsimp [a]; push_cast; ring,
      Complex.exp_add,Complex.exp_nat_mul,Complex.exp_nat_mul]
    simp [g,nome,Complex.exp_neg,Complex.exp_pi_mul_I]
  have GN (j : ℕ) : Complex.exp (-Real.pi*a* (-(j+1):ℂ)^2 + 2*Real.pi*(-Complex.I/2)*(-(j+1):ℂ))=g (j+1) := by
    rw [show -Real.pi*a* (-(j+1):ℂ)^2+2*Real.pi*(-Complex.I/2)*(-(j+1):ℂ)=
      ((j+1:ℕ):ℂ)*((Real.pi:ℂ)*Complex.I)+(((j+1)^2:ℕ):ℂ)*(-(Real.pi:ℂ)^2/(4*v)) by dsimp [a]; push_cast; ring,
      Complex.exp_add,Complex.exp_nat_mul,Complex.exp_nat_mul]
    simp [g,nome,Complex.exp_pi_mul_I]
  let b := fun j:ℕ => Complex.exp (-v*(2*j+1)^2)
  have sb : Summable b := cusp_sum hv
  have eqdual (j:ℤ) : -Real.pi/a*((j:ℂ)+I*(-I/2))^2 = -v*(2*j+1)^2 := by
    dsimp [a]; field_simp; ring_nf; simp [I_sq,I_pow_four]; ring
  have sd := Complex.tsum_exp_neg_quadratic ha (-I/2)
  simp_rw [eqdual] at sd
  have lhs := pair_int (g:=fun j:ℤ=>Complex.exp (-Real.pi*a*j^2+2*Real.pi*(-I/2)*j))
    G (fun j=>by simpa using GN j) sg ((summable_nat_add_iff 1).mpr sg)
  have rhs := pair_int (g:=fun j:ℤ=>Complex.exp (-v*(2*j+1)^2)) (A:=b) (B:=b)
    (fun j=>by simp [b]) (fun j=>by simp [b]; ring_nf) sb sb
  rw [lhs,rhs] at sd
  have base : (∑' j, g j)=1+∑' j, g (j+1) := by convert sg.tsum_eq_zero_add using 2; simp [g]
  have B : (∑' j,b j)=Complex.exp (-v)*(1+cuspError v) := by
    rw [sb.tsum_eq_zero_add]
    simp only [b,Nat.cast_zero,mul_zero,zero_add,one_pow,mul_one,cuspError,mul_add,mul_one,←tsum_mul_left]
    congr 1
    apply tsum_congr
    intro j
    rw [←Complex.exp_add]
    congr 1
    push_cast;ring
  rw [B] at sd
  change 2*(∑' j,g j)-1 = _
  linear_combination sd+base
theorem normalized (v : ℂ) (hv : 0<v.re) :
    alternate (nome v) = ((4 / Real.sqrt Real.pi : ℝ):ℂ)*v^(1/2:ℂ)*
      Complex.exp (-v)*(1+cuspError v) := by
  rw [modular v hv]
  congr 2
  have hP : 0 < Real.pi/4 := by positivity
  have hV : v≠0 := by rintro rfl; simp at hv
  have e : ((Real.pi:ℂ)/(4*v)) = ((Real.pi/4:ℝ):ℂ)*v⁻¹ := by push_cast; ring
  have arg : v.arg≠Real.pi := fun w => (not_lt_of_ge hv.le) (Complex.arg_eq_pi_iff.mp w).1
  have CP : ∀ (r:ℝ) (u:ℂ), 0<r → u≠0 → ((r:ℂ)*u)^(1/2:ℂ)=(r:ℂ)^(1/2:ℂ)*u^(1/2:ℂ) := by
    intro r u hr hu
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hu),
      Complex.log_ofReal_mul hr hu, add_mul,Complex.exp_add,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),Complex.cpow_def_of_ne_zero hu,
      Complex.ofReal_log hr.le]
  have SR : ((Real.pi/4:ℝ):ℂ)^(1/2:ℂ)=((Real.sqrt Real.pi / 2 : ℝ):ℂ) := by
    have half : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by norm_num
    rw [half,← Complex.ofReal_cpow hP.le,← Real.sqrt_eq_rpow,Real.sqrt_div Real.pi_pos.le]
    norm_num
  rw [e,CP _ _ hP (inv_ne_zero hV),Complex.inv_cpow _ _ arg,SR]
  push_cast
  field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hV)]
  norm_num

/-- Any fixed point of the logarithmic cusp equation yields a root of the
literal defining series. The analytic existence of this fixed point is separate. -/
theorem inverse_of_log_fixed {v x : ℂ} (hv : 0 < v.re) (hw : 1-2*x-2*x^2 ≠ 0)
    (hE : 1+cuspError v ≠ 0)
    (hfix : v = Complex.log (((4/Real.sqrt Real.pi:ℝ):ℂ)/(1-2*x-2*x^2))+
      Complex.log v/2 + Complex.log (1+cuspError v)) :
    nome v = x+x^2 + ∑' j : ℕ,(-1:ℂ)^j*(nome v)^((j+2)^2) := by
  apply (alternate_eq_iff _ _ (norm_nome_lt v hv)).mp
  rw [normalized v hv]
  let C : ℂ := ((4/Real.sqrt Real.pi:ℝ):ℂ)
  have hp : C≠0 := Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos).ne')
  have hV : v≠0 := by rintro rfl; simp at hv
  have e := congrArg Complex.exp hfix
  rw [Complex.exp_add,Complex.exp_add,Complex.exp_log (div_ne_zero hp hw),Complex.exp_log hE,
    show Complex.log v/2 = Complex.log v*(1/2:ℂ) by ring,
    ← Complex.cpow_def_of_ne_zero hV] at e
  rw [Complex.exp_neg]
  change C*v^(1/2:ℂ)*(Complex.exp v)⁻¹*(1+cuspError v)=_
  field_simp [Complex.exp_ne_zero v]
  field_simp [hw] at e
  linear_combination -e

end
end HannaModular

namespace HannaModular
open Complex Filter Topology
noncomputable section

private abbrev P (j : ℕ) : ℝ := 4*(j+1)*(j+2)
private def term (j : ℕ) (v : ℂ) : ℂ := Complex.exp (-(P j:ℂ)*v)
private theorem err : cuspError = fun v => ∑' j,term j v := by
  funext v; unfold cuspError; apply tsum_congr; intro j; unfold term P
  push_cast; congr 1; ring

private theorem term_norm (j : ℕ) (v : ℂ) : ‖term j v‖ = Real.exp (-P j*v.re) := by
  rw [term,Complex.norm_exp,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,neg_mul]
private theorem term_bound (r : ℝ) (hr : 0 ≤ r) (v : ℂ) (hv : r ≤ v.re) (j : ℕ) :
    ‖term j v‖ ≤ Real.exp (-8*r)^(j+1) := by
  rw [term_norm,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  have p : 8*((j:ℝ)+1) ≤ P j := by unfold P; nlinarith [sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]
  have p0 : 0 ≤ P j := by unfold P; positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) p0, mul_nonneg (sub_nonneg.mpr p) hr]
private theorem exp6 : Real.exp (-6) ≤ (1/400:ℝ) := by
  rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have h : (2718/1000:ℝ)^6 ≤ (Real.exp 1)^6 := by
    gcongr; linarith [Real.exp_one_gt_d9]
  rw [←Real.exp_nat_mul] at h
  norm_num at h ⊢; linarith
private theorem tight (j : ℕ) (v : ℂ) (hv : 3/4 ≤ v.re) :
    ‖term j v‖ ≤ (1/400:ℝ)^(j+1) :=
  (term_bound (3/4) (by norm_num) v hv j).trans (by
    apply pow_le_pow_left₀ (Real.exp_nonneg _) _; norm_num; exact exp6)

theorem cuspError_small {v : ℂ} (hv : 3/4 ≤ v.re) : ‖cuspError v‖ ≤ 1/399 := by
  have g := (hasSum_geometric_of_lt_one (show 0 ≤ (1/400:ℝ) by norm_num) (by norm_num)).mul_right (1/400:ℝ)
  have H (j : ℕ) : ‖term j v‖ ≤ ((1/400:ℝ)^j)*(1/400) := by simpa [pow_succ] using tight j v hv
  have S := Summable.of_norm_bounded g.summable H
  rw [err]
  apply (norm_tsum_le_tsum_norm S.norm).trans
  apply (Summable.tsum_le_tsum H S.norm g.summable).trans
  rw [g.tsum_eq];norm_num

private theorem dTerm (j : ℕ) (v : ℂ) : HasDerivAt (term j) (term j v*(-(P j:ℂ))) v := by
  unfold term
  simpa using ((hasDerivAt_id v).const_mul (-(P j:ℂ))).cexp

private theorem baseSeries :
    Summable (fun j:ℕ => Real.exp (-4)^j) := summable_geometric_of_lt_one
      (Real.exp_nonneg _) (by rw [Real.exp_lt_one_iff];norm_num)

private theorem baseBound (j : ℕ) (v : ℂ) (hv : 1/2 < v.re) :
    ‖term j v‖ ≤ Real.exp (-4)^j := by
  have h:=term_bound (1/2) (by norm_num) v hv.le j
  norm_num at h
  exact h.trans (pow_le_pow_of_le_one (Real.exp_nonneg _) (by rw [Real.exp_le_one_iff];norm_num) (by omega))

theorem error_diff {v : ℂ} (hv : 1/2 < v.re) : DifferentiableAt ℂ cuspError v := by
  rw [err]
  have hO : IsOpen {v:ℂ | 1/2 < v.re} := isOpen_lt continuous_const Complex.continuous_re
  apply (Complex.differentiableOn_tsum_of_summable_norm baseSeries (F:=term) _ hO _ v hv).differentiableAt (hO.mem_nhds hv)
  · intro j v hv;exact (dTerm j v).differentiableAt.differentiableWithinAt
  · exact fun j v hv=>baseBound j v hv

private theorem indices (j : ℕ) : (j:ℝ)+1 ≤ (2:ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih => have := one_le_pow₀ (show 1 ≤ (2:ℝ) by norm_num) (n:=j); push_cast; rw [pow_succ];linarith

theorem cuspError_deriv_small {v : ℂ} (hv : 3/4 ≤ v.re) : ‖deriv cuspError v‖ ≤ 21/1000 := by
  have hO : IsOpen {v:ℂ | 1/2 < v.re} := isOpen_lt continuous_const Complex.continuous_re
  have hD := Complex.hasSum_deriv_of_summable_norm baseSeries (F:=term)
    (fun j y _ =>(dTerm j y).differentiableAt.differentiableWithinAt) hO
    (fun j y hy=>baseBound j y hy) (show v∈{v:ℂ | 1/2<v.re} by change 1/2<v.re;linarith)
  rw [err,← hD.tsum_eq]
  have g := (hasSum_geometric_of_lt_one (show 0 ≤ (1/100:ℝ) by norm_num) (by norm_num)).mul_left (8/400:ℝ)
  have D (j : ℕ) : ‖deriv (term j) v‖ ≤ (8/400:ℝ)*(1/100)^j := by
    rw [(dTerm j v).deriv,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ P j by unfold P; positivity)]
    have p : P j ≤ 8*(4:ℝ)^j := by
      have hi:=indices j
      have hi2 : (j:ℝ)+2 ≤ 2*2^j := by have := one_le_pow₀ (show 1 ≤ (2:ℝ) by norm_num) (n:=j);linarith
      calc P j ≤ 4*(2:ℝ)^j*(2*2^j) := by unfold P; gcongr
           _ = _ := by rw [show (4:ℝ)=2*2 by norm_num,mul_pow];ring
    apply (mul_le_mul (tight j v hv) p (by unfold P; positivity) (by positivity)).trans_eq
    rw [pow_succ,show (1/100:ℝ)=1/400*4 by norm_num,mul_pow];ring
  apply (norm_tsum_le_tsum_norm hD.summable.norm).trans
  apply (Summable.tsum_le_tsum D hD.summable.norm g.summable).trans
  rw [g.tsum_eq];norm_num

end
end HannaModular

namespace HannaModular
open Complex Filter Topology
noncomputable section

def adjust (v : ℂ) := Complex.log v / 2 + Complex.log (1+cuspError v)
def slope (v : ℂ) := v⁻¹/2+(1+cuspError v)⁻¹*deriv cuspError v

private theorem val_log {v : ℂ} (h : 3/4 ≤ v.re) : 0 < (1+cuspError v).re := by
  have he := cuspError_small h
  have p := Complex.abs_re_le_norm (cuspError v)
  rw [Complex.add_re,Complex.one_re]; linarith [(abs_le.mp (p.trans he)).1]

theorem adjust_hasDeriv {v : ℂ} (h : 3/4 ≤ v.re) : HasDerivAt adjust (slope v) v := by
  have D := (error_diff (by linarith : 1/2 < v.re)).hasDerivAt
  have B := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (val_log h)))).comp v
    ((hasDerivAt_const v (1:ℂ)).add D)
  have A := Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith : 0 < v.re)))
  change HasDerivAt (fun w => Complex.log w / 2 + Complex.log (1+cuspError w)) _ _
  simpa [slope,Function.comp_def] using (A.div_const 2).fun_add B

theorem slope_small {v : ℂ} (h : 3/4 ≤ v.re) : ‖slope v‖ ≤ 7/10 := by
  have a : 3/4 ≤ ‖v‖ := h.trans (Complex.re_le_norm _)
  have he:=cuspError_small h
  have b : 398/399 ≤ ‖1+cuspError v‖ := by
    have H:=norm_sub_le (1+cuspError v) (cuspError v)
    rw [add_sub_cancel_right,norm_one] at H;linarith
  have ia : ‖v‖⁻¹ ≤ 4/3 := by rw [inv_le_comm₀ (by linarith) (by norm_num)];norm_num;exact a
  have ib : ‖1+cuspError v‖⁻¹ ≤ 399/398 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)];norm_num;exact b
  apply (norm_add_le ..).trans
  rw [norm_div,norm_inv,norm_mul,norm_inv]
  have e := mul_le_mul ib (cuspError_deriv_small h) (norm_nonneg _) (by norm_num)
  norm_num
  linarith

def half : Set ℂ := {v|3/4 ≤ v.re}
private theorem adjust_lip {a b : ℂ} (ha : a∈half) (hb : b∈half) :
    ‖adjust a-adjust b‖ ≤ (7/10:ℝ)*‖a-b‖ :=
  (convex_halfSpace_re_ge (3/4)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hv => (adjust_hasDeriv hv).hasDerivWithinAt) (fun _ hv=>slope_small hv) hb ha

private theorem maps_half {L : ℂ} (h : 94/100 ≤ L.re) {v : ℂ} (hv : v∈half) :
    3/4 < (L+adjust v).re := by
  have ha : 3/4 ≤ ‖v‖ := hv.trans (Complex.re_le_norm _)
  have hLog := (Real.log_le_log (by norm_num : 0 < (3/4:ℝ)) ha)
  have A := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (3/4:ℝ))
  have he := cuspError_small hv
  have B := (Complex.abs_re_le_norm (Complex.log (1+cuspError v))).trans
    (Complex.norm_log_one_add_half_le_self (by linarith : ‖cuspError v‖ ≤ 1/2))
  simp only [adjust,Complex.add_re,Complex.div_ofNat_re,Complex.log_re v]
  norm_num at A
  linarith [(abs_le.mp B).1]

private theorem parameter (w : ℂ) (hw : w≠0) (hh : ‖w‖ ≤ 84/100) :
    (94/100:ℝ) < (Complex.log (((4/Real.sqrt Real.pi:ℝ):ℂ)/w)).re := by
  rw [Complex.log_re,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hp : Real.sqrt Real.pi < 25/14 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d4]
  have hC : (56/25:ℝ)<4/Real.sqrt Real.pi := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)];linarith
  have hh' : (2*(4/3):ℝ) ≤ (4/Real.sqrt Real.pi)/‖w‖ := by
    rw [le_div_iff₀ (norm_pos_iff.mpr hw)];linarith
  have hL:=Real.log_le_log (by norm_num : 0 < (2*(4/3):ℝ)) hh'
  rw [Real.log_mul (by norm_num) (by norm_num)] at hL
  have B := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (4/3:ℝ))
  norm_num at B
  linarith [Real.log_two_gt_d9]

theorem cusp_fixed {L : ℂ} (hL : 94/100 ≤ L.re) :
    ∃! v : ℂ, v ∈ half ∧ v = L+adjust v := by
  let F := fun v=>L+adjust v
  have maps : Set.MapsTo F half half := fun v hv => (maps_half hL hv).le
  let K : NNReal := ⟨7/10,by norm_num⟩
  have con : ContractingWith K (maps.restrict F half half) := by
    refine ⟨by exact_mod_cast (show (7/10:ℝ)<1 by norm_num),LipschitzWith.of_dist_le_mul ?_⟩
    intro a b
    change dist (F a.val) (F b.val) ≤ (7/10:ℝ)*dist a.val b.val
    simp only [dist_eq_norm,F]
    change ‖(L+adjust a.val)-(L+adjust b.val)‖ ≤ (7/10:ℝ)*‖a.val-b.val‖
    simpa only [add_sub_add_left_eq_sub] using adjust_lip a.property b.property
  have cls : IsClosed half := isClosed_le continuous_const Complex.continuous_re
  have one : (1:ℂ)∈half := by change (3/4:ℝ) ≤ (1:ℂ).re;norm_num
  obtain ⟨v,hv,hf,_,_⟩ := con.exists_fixedPoint' cls.isComplete maps one (edist_ne_top (1:ℂ) _)
  have E : F v=v := hf
  refine ⟨v,⟨hv,E.symm⟩,?_⟩
  rintro y ⟨hy,ey⟩
  have e : y-v=adjust y-adjust v := by change L+adjust v=v at E; linear_combination ey+E
  have h := adjust_lip hy hv
  rw [← e] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-v)]))

theorem near_root (x : ℂ) (hw : 1-2*x-2*x^2 ≠ 0) (h : ‖1-2*x-2*x^2‖ ≤ 84/100) :
    ∃ v : ℂ, 3/4 < v.re ∧ nome v = x+x^2+∑' j : ℕ,(-1:ℂ)^j*(nome v)^((j+2)^2) := by
  have hp := parameter _ hw h
  obtain ⟨v,⟨hv,e⟩,_⟩:=cusp_fixed hp.le
  have hv' := maps_half hp.le hv
  rw [←e] at hv'
  refine ⟨v,hv',inverse_of_log_fixed (by linarith) hw ?_ ?_⟩
  · exact fun hn=> by have := val_log hv;rw [hn] at this;simp at this
  · convert e using 1; unfold adjust;ring
def solve (L : ℂ) : ℂ := by
  classical
  exact if h : 94/100 ≤ L.re then Classical.choose (cusp_fixed h) else 1

theorem solve_spec {L : ℂ} (h : 94/100 ≤ L.re) :
    solve L ∈ half ∧ solve L=L+adjust (solve L) := by
  rw [solve,dif_pos h]
  exact (Classical.choose_spec (cusp_fixed h)).1

private theorem solve_lip : LipschitzOnWith 4 solve {L:ℂ | 94/100 ≤ L.re} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  obtain ⟨ax,ex⟩:=solve_spec hx
  obtain ⟨ay,ey⟩:=solve_spec hy
  have H:=adjust_lip ax ay
  have e : solve x-solve y=(x-y)+(adjust (solve x)-adjust (solve y)) := by linear_combination ex-ey
  have B:=norm_add_le (x-y) (adjust (solve x)-adjust (solve y))
  rw [←e] at B
  simp only [dist_eq_norm,NNReal.coe_ofNat]
  linarith [norm_nonneg (x-y)]

theorem solve_hasDeriv {L : ℂ} (h : 94/100 < L.re) :
    HasDerivAt solve (1/(1-slope (solve L))) L := by
  have nb : {L:ℂ|94/100 ≤ L.re} ∈ 𝓝 L :=
    Filter.mem_of_superset ((isOpen_lt continuous_const continuous_re).mem_nhds h) (fun (y:ℂ) (hh : (94/100:ℝ)<y.re) => hh.le)
  have A := solve_spec h.le
  have nz : 1-slope (solve L)≠0 := by
    intro e
    have b:=slope_small A.1
    rw [←sub_eq_zero.mp e,norm_one] at b;norm_num at b
  have EV : ((fun v => v-adjust v) ∘ solve) =ᶠ[𝓝 L] id := by
    filter_upwards [nb] with y hy
    change solve y-adjust (solve y)=y
    linear_combination (solve_spec hy).2
  exact HasDerivAt.of_comp_left (solve_lip.continuousOn.continuousAt nb)
    ((hasDerivAt_id _).sub (adjust_hasDeriv A.1)) (hasDerivAt_id L) nz EV

abbrev C0 : ℝ := 4/Real.sqrt Real.pi
def W (x : ℂ) := 1-2*x-2*x^2
def nearDomain : Set ℂ := {x | ‖W x‖ < 84/100 ∧ (C0:ℂ)/W x ∈ Complex.slitPlane}
def nearBranch (x : ℂ) := nome (solve (Complex.log ((C0:ℂ)/W x)))

private theorem wn {x : ℂ} (h : x∈nearDomain) : W x≠0 := by
  intro wz
  have H := h.2
  rw [wz,div_zero] at H
  simp at H

theorem nearBranch_holomorphic : DifferentiableOn ℂ nearBranch nearDomain := by
  intro x hx
  have hD : DifferentiableAt ℂ (fun x:ℂ=>(C0:ℂ)/W x) x := by
    unfold W
    fun_prop (disch := exact wn hx)
  have X := ((Complex.hasDerivAt_log hx.2).differentiableAt.comp x hD)
  have hP:=parameter _ (wn hx) hx.1.le
  have Y := (solve_hasDeriv hP).differentiableAt.comp x X
  have hV := (solve_spec hP.le).1
  have H : solve (Complex.log ((C0:ℂ)/W x)) ≠ 0 := by
    intro e
    change 3/4 ≤ (solve _).re at hV
    rw [e] at hV;norm_num at hV
  have N : DifferentiableAt ℂ nome (solve (Complex.log ((C0:ℂ)/W x))) := by
    unfold nome; fun_prop (disch := exact mul_ne_zero (by norm_num) H)
  exact (N.comp x Y).differentiableWithinAt

theorem nearBranch_equation {x : ℂ} (h : x∈nearDomain) :
    nearBranch x=x+x^2+∑' j:ℕ, (-1:ℂ)^j*(nearBranch x)^((j+2)^2) := by
  have hp:=parameter _ (wn h) h.1.le
  have H:=solve_spec hp.le
  have a : 3/4 ≤ (solve (Complex.log ((C0:ℂ)/W x))).re := H.1
  apply inverse_of_log_fixed (by linarith : 0 < (solve (Complex.log ((C0:ℂ)/W x))).re) (wn h)
  · intro e;have p := val_log H.1;rw [e] at p;simp at p
  · convert H.2 using 1;unfold adjust W; ring

end
end HannaModular
