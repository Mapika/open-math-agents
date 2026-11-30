import Mathlib
namespace SykoraOffsets
open Polynomial
/-- A positive power of a quadratic unit coordinate has integral trace
only if the original rational trace is integral. -/
theorem rational_trace {U : ℝ} (not0:U≠0) (n : ℕ) (hn:0<n) (q : ℤ)
    (h:U^n+(U⁻¹)^n=(q:ℝ)) (y:ℚ) (hy:(y:ℝ)=U+U⁻¹) : ∃ j:ℤ,(j:ℚ)=y := by
  have root (a b : ℝ) (ab:a*b=1) (s:a+b=q) : IsIntegral ℤ a := by
    refine ⟨X^2+(C (-q)*X+1), monic_X_pow_add (by compute_degree!),?_⟩
    simp only [eval₂_add,eval₂_pow,eval₂_mul,eval₂_X,eval₂_C,eval₂_one]
    change a^2+(((-q:ℤ):ℝ)*a+1)=0
    push_cast
    linear_combination a*s-ab
  have uv:U^n*(U⁻¹)^n=1:=by rw [←mul_pow,mul_inv_cancel₀ not0,one_pow]
  have A:=IsIntegral.of_pow hn (root _ _ uv h)
  have B:=IsIntegral.of_pow hn (root ((U⁻¹)^n) (U^n) ((mul_comm _ _).trans uv) ((add_comm _ _).trans h))
  have integ:IsIntegral ℤ (algebraMap ℚ ℝ y):=by
    change IsIntegral ℤ (y:ℝ)
    rw [hy];exact A.add B
  exact (IsIntegrallyClosed.isIntegral_iff (R:=ℤ) (K:=ℚ)).mp
    ((isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp integ)

/-- Literal quadratic coordinate U used for the square offset. -/
theorem divisibility (m d n:ℕ) (hd:0<d) (hn:0<n) (q:ℤ) :
    let z:=Real.sqrt ((m:ℝ)^2+d)
    let U:=((m:ℝ)+z)^2/(d:ℝ)
    U^n+(U⁻¹)^n=q → d∣4*m^2 := by
  intro z U h
  have dp:(0:ℝ)<d:=by exact_mod_cast hd
  have z2:z^2=(m:ℝ)^2+d:=Real.sq_sqrt (by positivity)
  have zp:0<z:=by dsimp [z];apply Real.sqrt_pos.mpr;positivity
  have up:0<U:=by dsimp [U];positivity
  have prod:U*((z-m)^2/(d:ℝ))=1:=by
    dsimp [U]; field_simp
    linear_combination (norm:=ring_nf) (z^2-(m:ℝ)^2+d)*z2
  have inv:U⁻¹=(z-m)^2/(d:ℝ):=by
    apply mul_left_cancel₀ up.ne'
    rw [mul_inv_cancel₀ up.ne',prod]
  let y:ℚ:=2+4*(m:ℚ)^2/d
  have repr:(y:ℝ)=U+U⁻¹:=by
    rw [inv];dsimp [y,U];push_cast
    field_simp
    linear_combination -2*z2
  obtain ⟨j,hj⟩:=rational_trace up.ne' n hn q h y repr
  dsimp [y] at hj
  field_simp at hj
  have hi:(d:ℤ)*(j-2)=4*(m:ℤ)^2:=by
    have hh:(j:ℤ)*d=2*d+4*(m:ℤ)^2:=by exact_mod_cast hj
    linear_combination hh
  apply Int.natCast_dvd_natCast.mp
  push_cast
  exact ⟨j-2,hi.symm⟩
end SykoraOffsets
#print axioms SykoraOffsets.rational_trace
#print axioms SykoraOffsets.divisibility
