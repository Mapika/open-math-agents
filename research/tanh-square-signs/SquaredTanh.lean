import Mathlib

/-!
# Nonvanishing of every even coefficient of exp(tanh(z)²)

The odd-denominator Riccati and exponential coefficient lemmas below are adapted
from the signed A354399 proof at
https://github.com/lefttosolve2/open-math-agents/pull/100864 .
The square of tanh has initial coefficients 0, 0, 1, 0, as required here.
The argument keeps the full dyadic factor of the factorial-scaled coefficient.
-/

namespace OMA.S_oeis_a354425

noncomputable def sinhS : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if Odd n then (1 : ℚ) / (n.factorial : ℚ) else 0)

noncomputable def coshS : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if Even n then (1 : ℚ) / (n.factorial : ℚ) else 0)

/-- The square of the formal hyperbolic tangent. -/
noncomputable def g : PowerSeries ℚ := (sinhS * coshS⁻¹)^2

/-- Hardin's A009277. The exponent has zero constant term, so the
coefficient of degree 2k uses only finitely many exponential summands. -/
noncomputable def A009277 (k : ℕ) : ℚ :=
  ((2*k).factorial : ℚ) * ∑ m ∈ Finset.range (2*k+1),
    PowerSeries.coeff (R := ℚ) (2*k) (g^m) / (m.factorial : ℚ)

def P (k : ℕ) : Prop := SignType.sign (A009277 k) = SignType.sign (A009277 (k+1))

/-- The zero-based enumeration index is one less than the OEIS position. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n-1)

end OMA.S_oeis_a354425
namespace SquaredTanh

/-- Rationals with odd denominator. -/
def integral : Subring ℚ where
  carrier := {x | ∃ a b : ℤ, Odd b ∧ x*(b:ℚ)=a}
  one_mem' := ⟨1,1,by decide,by norm_num⟩
  zero_mem' := ⟨0,1,by decide,by norm_num⟩
  add_mem' := by
    rintro x y ⟨a,b,hb,xk⟩ ⟨c,d,hd,yk⟩
    refine ⟨a*d+c*b,b*d,hb.mul hd,?_⟩
    push_cast;linear_combination (d:ℚ)*xk+(b:ℚ)*yk
  mul_mem' := by
    rintro x y ⟨a,b,hb,xk⟩ ⟨c,d,hd,yk⟩
    refine ⟨a*c,b*d,hb.mul hd,?_⟩
    push_cast;linear_combination y*(d:ℚ)*xk+(a:ℚ)*yk
  neg_mem' := by
    rintro x ⟨a,b,hb,h⟩
    refine ⟨-a,b,hb,?_⟩;push_cast;linarith

theorem mem_integral_iff (x : ℚ) : x ∈ integral ↔ ∃ a b : ℤ, Odd b ∧ x*(b:ℚ)=a := Iff.rfl

theorem inverse_odd {n : ℕ} (h : Odd n) : (n:ℚ)⁻¹ ∈ integral := by
  refine ⟨1,(n:ℤ),by exact_mod_cast h,?_⟩
  push_cast;field_simp [show (n:ℚ)≠0 by obtain ⟨k,hk⟩:=h;exact_mod_cast (show n≠0 by omega)]

theorem odd_nonzero {a : ℚ} (h : a ∈ integral) : 1+2*a ≠ 0 := by
  rintro eqn
  obtain ⟨c,b,⟨k, hk⟩,hcb⟩ := h
  have hh : (b:ℚ)=-2*(c:ℚ) := by linear_combination (b:ℚ)*eqn - 2*hcb
  have h' : b = -2*c := by exact_mod_cast hh
  omega
end SquaredTanh


namespace SquaredTanh
open PowerSeries OMA.S_oeis_a354425

noncomputable def tanhS : PowerSeries ℚ := sinhS * coshS⁻¹

theorem coshS_zero : constantCoeff coshS=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply]; simp [coshS]

theorem tanhS_zero : constantCoeff tanhS = 0 := by
  rw [tanhS,map_mul,←coeff_zero_eq_constantCoeff_apply sinhS]
  simp [sinhS]

private theorem sinhS_deriv : derivative ℚ sinhS = coshS := by
  ext n
  rw [coeff_derivative]
  simp only [sinhS,coshS,coeff_mk,Nat.odd_add_one,Nat.not_odd_iff_even,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  split_ifs <;> simp_all
  field_simp

private theorem coshS_deriv : derivative ℚ coshS = sinhS := by
  ext n
  rw [coeff_derivative]
  simp only [sinhS,coshS,coeff_mk,Nat.even_add_one,Nat.not_even_iff_odd,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  split_ifs <;> simp_all
  field_simp

theorem tanhS_deriv : derivative ℚ tanhS = 1 - tanhS^2 := by
  have unit : coshS * coshS⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    rw [coshS_zero];norm_num
  rw [tanhS,Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_inv',sinhS_deriv,coshS_deriv]
  linear_combination unit

end SquaredTanh

namespace SquaredTanh
open PowerSeries Finset OMA.S_oeis_a354425
theorem riccati_coeffs (T : PowerSeries ℚ) (hz : constantCoeff T=0)
    (hoe : derivative ℚ T = 1-T^2) (n : ℕ) :
    coeff n T ∈ integral ∧ (Even n → coeff n T=0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply,hz]
      exact ⟨integral.zero_mem,fun _ => rfl⟩
    | succ n =>
      have eqn := congrArg (coeff n) hoe
      rw [coeff_derivative,map_sub,coeff_one,pow_two,coeff_mul] at eqn
      have mem (p : ℕ×ℕ) (hp : p ∈ antidiagonal n) :
          coeff p.1 T*coeff p.2 T ∈ integral := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        exact integral.mul_mem (ih p.1 (by omega)).1 (ih p.2 (by omega)).1
      by_cases ev : Even (n+1)
      · have zero : ∑ p ∈ antidiagonal n,coeff p.1 T*coeff p.2 T = 0 := by
          apply sum_eq_zero
          intro p hp
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rcases ev with ⟨w,hw⟩
          by_cases e : Even p.1
          · rw [(ih p.1 (by omega)).2 e,zero_mul]
          · have e2 : Even p.2 := by
              rw [Nat.even_iff] at e ⊢;omega
            rw [(ih p.2 (by omega)).2 e2,mul_zero]
        have n0 : n≠0 := by intro h;subst n;norm_num at ev
        rw [if_neg n0,zero,sub_zero] at eqn
        have ck : coeff (n+1) T=0 := (mul_eq_zero.mp eqn).resolve_right (by positivity)
        rw [ck];exact ⟨integral.zero_mem,fun _=>rfl⟩
      · have rhs : (if n=0 then (1:ℚ) else 0) - ∑ p ∈ antidiagonal n,coeff p.1 T*coeff p.2 T ∈ integral := by
          apply integral.sub_mem _ (integral.sum_mem mem)
          split <;> simp
        have inv := inverse_odd (Nat.not_even_iff_odd.mp ev)
        have inv' : ((n:ℚ)+1)⁻¹ ∈ integral := by simpa using inv
        refine ⟨?_,fun q=>False.elim (ev q)⟩
        rw [←eqn] at rhs
        simpa [mul_assoc,(by positivity : (n:ℚ)+1≠0)] using integral.mul_mem rhs inv'

end SquaredTanh


namespace SquaredTanh
open PowerSeries Finset
open OMA.S_oeis_a354425

theorem pow_integral (U : PowerSeries ℚ) (h : ∀ j, coeff j U ∈ integral) (m j : ℕ) :
    coeff j (U^m) ∈ integral := by
  induction m generalizing j with
  | zero => rw [pow_zero,coeff_one];split <;> simp
  | succ m ih =>
    rw [pow_succ,coeff_mul]
    exact integral.sum_mem (fun t _ => integral.mul_mem (ih t.1) (h t.2))

theorem low_powers (U : PowerSeries ℚ) (h0 : coeff 0 U=1) (h1 : coeff 1 U=0) (m:ℕ) :
    coeff 0 (U^m)=1 ∧ coeff 1 (U^m)=0 ∧ coeff 2 (U^m)=m*coeff 2 U := by
  induction m with
  | zero => simp [coeff_one]
  | succ m ih =>
    rw [pow_succ]
    simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      Finset.sum_range_zero,ih.1,ih.2.1,ih.2.2,h0,h1]
    norm_num
    ring

theorem shifted_coef (U : PowerSeries ℚ) (n m : ℕ) :
    coeff (2*n) ((X^2*U)^m) = if m ≤ n then coeff (2*n-2*m) (U^m) else 0 := by
  rw [mul_pow,←pow_mul,coeff_X_pow_mul']
  split_ifs <;> first | rfl | omega

private theorem factor_small {m n : ℕ} (hm : m+2 ≤ n) :
    ∃ t:ℕ, n.factorial = 2*t*m.factorial := by
  obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial hm
  obtain ⟨v,hv⟩ := Nat.even_mul_succ_self (m+1)
  refine ⟨v*k,?_⟩
  rw [hk,Nat.factorial_succ,Nat.factorial_succ]
  change (m+2)*((m+1)*m.factorial)*k = _
  calc _ = ((m+1)*(m+2))*m.factorial*k := by ring
       _ = _ := by rw [hv];ring

private theorem smaller_term (U : PowerSeries ℚ) (hint : ∀ j,coeff j U∈integral)
    (h0 : coeff 0 U=1) (h1 : coeff 1 U=0) {n m : ℕ} (hm : m < n) :
    ∃ t:ℚ, t∈integral ∧ (n.factorial:ℚ)*(coeff (2*n) ((X^2*U)^m)/m.factorial)=2*t := by
  rw [shifted_coef,if_pos hm.le]
  have d : (m.factorial:ℚ) ≠ 0 := by positivity
  by_cases h : m+2 ≤ n
  · obtain ⟨k,hk⟩ := factor_small h
    refine ⟨k*coeff (2*n-2*m) (U^m),integral.mul_mem (by simp) (pow_integral U hint _ _),?_⟩
    rw [hk]; push_cast; field_simp
  · have he : n=m+1 := by omega
    subst n
    rw [show 2*(m+1)-2*m=2 by omega,(low_powers U h0 h1 m).2.2,Nat.factorial_succ]
    obtain ⟨k,hk⟩ := Nat.even_mul_succ_self m
    refine ⟨k*coeff 2 U,integral.mul_mem (by simp) (hint 2),?_⟩
    have hv : (m:ℚ)*(m+1)=k+k := by exact_mod_cast hk
    push_cast
    field_simp [d]
    linear_combination (coeff 2 U)*hv

theorem odd_from_slope (U : PowerSeries ℚ) (gU : g=X^2*U) (h0 : coeff 0 U=1)
    (h1 : coeff 1 U=0) (hi : ∀ j,coeff j U∈integral) (n : ℕ) : ∃ u : ℚ, u ∈ integral ∧ (n.factorial : ℚ)*A009277 n = ((2*n).factorial : ℚ)*(1+2*u) := by
  let term (m:ℕ) : ℚ := (n.factorial:ℚ)*(coeff (2*n) (g^m)/m.factorial)
  have top : term n=1 := by
    dsimp [term];rw [gU,shifted_coef,if_pos le_rfl,Nat.sub_self,(low_powers U h0 h1 _).1]
    field_simp
  have beyond (m:ℕ) (hm : n < m) : term m=0 := by
    simp [term,gU,shifted_coef,hm.not_ge]
  have sum_eq : ∑ m ∈ range (2*n+1), term m = 1+∑ m ∈ range n, term m := by
    rw [←sum_subset (s₁:=range (n+1)) (s₂:=range (2*n+1)) (range_mono (by omega)) (by
      intro m _ h; exact beyond m (by simpa using h)),sum_range_succ,top,add_comm]
  have small (m) (hm : m∈range n) : ∃ t:ℚ,t∈integral ∧ term m=2*t := by
    simpa [term,gU] using smaller_term U hi h0 h1 (mem_range.mp hm)
  have half : ∀ m∈range n, term m/2∈integral := by
    intro m hm;obtain ⟨t,ht,he⟩ := small m hm;simpa [he] using ht
  have hx : ∑ m ∈ range n, term m = 2*∑ m ∈ range n, term m/2 := by
    rw [Finset.mul_sum];apply sum_congr rfl;intro m _;ring
  refine ⟨_,integral.sum_mem half,?_⟩
  rw [←hx,←sum_eq]
  unfold A009277
  dsimp [term]
  rw [←Finset.mul_sum]
  ring
end SquaredTanh

namespace SquaredTanh
open PowerSeries OMA.S_oeis_a354425
theorem odd_from_coeff (h0 : coeff 0 g=0) (h1 : coeff 1 g=0) (h2 : coeff 2 g=1)
    (h3 : coeff 3 g=0) (hi : ∀ j, coeff j g ∈ integral) (n : ℕ) : ∃ u : ℚ, u ∈ integral ∧ (n.factorial : ℚ)*A009277 n = ((2*n).factorial : ℚ)*(1+2*u) := by
  let U : PowerSeries ℚ := mk (fun k => coeff (k+2) g)
  apply odd_from_slope U _ _ _ _ n
  · ext i
    rw [coeff_X_pow_mul']
    split_ifs with h
    · simp [U,coeff_mk,Nat.sub_add_cancel h]
    · interval_cases i <;> assumption
  · simpa [U,coeff_mk] using h2
  · simpa [U,coeff_mk] using h3
  · intro j; simpa [U,coeff_mk] using hi (j+2)
end SquaredTanh
namespace SquaredTanh
open PowerSeries Finset OMA.S_oeis_a354425

private theorem factorial_ratio (n : ℕ) : ∃ q : ℕ, Odd q ∧
    (2*n).factorial = 2^n * n.factorial * q := by
  induction n with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨q,hq,eqn⟩ := ih
    refine ⟨(2*n+1)*q, (show Odd (2*n+1) from ⟨n,rfl⟩).mul hq, ?_⟩
    rw [show 2*(n+1)=2*n+2 by omega,Nat.factorial_succ (2*n+1),
      Nat.factorial_succ (2*n),eqn,Nat.factorial_succ n,pow_succ]
    ring

theorem normalized_odd (n : ℕ) : ∃ u : ℚ, u ∈ integral ∧
    (n.factorial : ℚ)*A009277 n = ((2*n).factorial : ℚ)*(1+2*u) := by
  have z : coeff 0 tanhS = 0 := (coeff_zero_eq_constantCoeff_apply _).trans tanhS_zero
  have q := congrArg (coeff 0) tanhS_deriv
  rw [coeff_derivative,map_sub,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
    map_pow,tanhS_zero] at q
  have h1 : coeff 1 tanhS=1 := by simpa using q
  have hs (j : ℕ) := riccati_coeffs tanhS tanhS_zero tanhS_deriv j
  have h2 : coeff 2 tanhS=0 := (hs 2).2 (by decide)
  have hG : g = tanhS^2 := rfl
  apply odd_from_coeff _ _ _ _ _ n
  all_goals rw [hG]
  · simp [pow_two, coeff_mul,z]
  · simp [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,z]
  · norm_num [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,z,h1]
  · norm_num [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,z,h1,h2]
  · exact pow_integral _ (fun j => (hs j).1) 2

/-- The factorial-scaled coefficient has exact 2-adic valuation n. -/
theorem dyadic (n : ℕ) : ∃ a b : ℤ, Odd a ∧ Odd b ∧
    A009277 n * (b:ℚ) = (2:ℚ)^n * (a:ℚ) := by
  obtain ⟨u,hu,H⟩ := normalized_odd n
  obtain ⟨a,b,hb,hh⟩ := hu
  obtain ⟨q,hq,eqn⟩ := factorial_ratio n
  rw [eqn] at H
  push_cast at H
  have eq : A009277 n = (2:ℚ)^n*(q:ℚ)*(1+2*u) := by
    apply mul_left_cancel₀ (show (n.factorial:ℚ) ≠ 0 by positivity)
    linear_combination H
  have hq' : Odd (q:ℤ) := by exact_mod_cast hq
  refine ⟨(q:ℤ)*(b+2*a), b, hq'.mul (hb.add_even ⟨a, by ring⟩), hb, ?_⟩
  rw [eq];push_cast
  linear_combination (2:ℚ)^n*q*2*hh

theorem nonzero (n : ℕ) : A009277 n ≠ 0 := by
  obtain ⟨u,hu,H⟩ := normalized_odd n
  intro z
  rw [z,mul_zero] at H
  exact (mul_ne_zero (by positivity) (odd_nonzero hu)) H.symm

end SquaredTanh
namespace SquaredTanh
open OMA.S_oeis_a354425

theorem valuation (n : ℕ) : padicValRat 2 (A009277 n) = n := by
  obtain ⟨a,b,ha,hb,h⟩ := dyadic n
  have unit {z : ℤ} (hz : Odd z) : (z : ℚ) ≠ 0 ∧ padicValRat 2 (z:ℚ) = 0 := by
    obtain ⟨k,hk⟩ := hz
    constructor
    · exact_mod_cast (show z ≠ 0 by omega)
    · rw [padicValRat.of_int]
      exact_mod_cast (padicValInt.eq_zero_of_not_dvd (p:=2) (z:=z) (by
        change ¬ (2:ℤ) ∣ z
        omega))
  have H := congrArg (padicValRat 2) h
  rw [padicValRat.mul (nonzero n) (unit hb).1,
      padicValRat.mul (pow_ne_zero n (by norm_num)) (unit ha).1,
      (unit ha).2,(unit hb).2,padicValRat.pow] at H
  have s : padicValRat 2 (2:ℚ)=1 := padicValRat.self (p:=2) (by decide)
  simpa [s] using H
end SquaredTanh
