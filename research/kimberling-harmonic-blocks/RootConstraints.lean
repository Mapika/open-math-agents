import MinimalTail
import UnitRoots
import SimpleRoots

namespace HarmonicSpectral
open Polynomial

namespace TailPolynomial
variable {a : ℕ → ℤ} {N : ℕ} {q : ℚ[X]}
local notation "P" => q.map (algebraMap ℚ ℂ)

private theorem no_drop (h : TailPolynomial a N q) {z : ℂ} {r : ℂ[X]}
    (heq : P = (X-C z)*r) : act r (suffix a N) ≠ 0 := by
  have hl : (P).leadingCoeff = 1 := h.monic.map _
  have hmon : r.Monic := by
    change r.leadingCoeff=1
    simpa [heq,leadingCoeff_mul] using hl
  intro hk
  have hmin := h.least N le_rfl r hmon hk
  have hd := congrArg natDegree heq
  rw [natDegree_map_eq_of_injective Rat.cast_injective,natDegree_mul (X_sub_C_ne_zero _) hmon.ne_zero,natDegree_X_sub_C] at hd
  omega

theorem disk (h : TailPolynomial a N q) {A L : ℂ} {K : ℝ}
    (hA : A ≠ 0) (hL : 1 < ‖L‖) (hs : ∀ n, ‖suffix a N n-A*L^n‖ ≤ K)
    {z : ℂ} (hz : (P).eval z = 0) (hn : z ≠ L) : ‖z‖ ≤ 1 := by
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hz
  have hroot := leading_root hA hL hs h.kills
  rw [hr,eval_mul,eval_sub,eval_X,eval_C] at hroot
  have hrL := (mul_eq_zero.mp hroot).resolve_left (sub_ne_zero.mpr (Ne.symm hn))
  by_contra! hgt
  exact h.no_drop hr (remove_factor hs hrL hgt (hr ▸ h.kills))

theorem simple_outside (h : TailPolynomial a N q) {A L : ℂ} {K : ℝ} (hA : A ≠ 0)
    (hL : 1 < ‖L‖) (hs : ∀ n, ‖suffix a N n-A*L^n‖ ≤ K)
    {z : ℂ} (hz : 1 ≤ ‖z‖) : ¬ (X-C z)^2 ∣ P := by
  rintro ⟨r,hr⟩
  rw [pow_two,mul_assoc] at hr
  have hk := hr ▸ h.kills
  apply h.no_drop hr
  by_cases he : z=L
  · subst z
    exact remove_factor hs (by simp) hL hk
  · have hroot := leading_root hA hL hs h.kills
    rw [hr,eval_mul,eval_mul,eval_sub,eval_X,eval_C] at hroot
    have hrL := (mul_eq_zero.mp ((mul_eq_zero.mp hroot).resolve_left (sub_ne_zero.mpr (Ne.symm he)))).resolve_left (sub_ne_zero.mpr (Ne.symm he))
    rcases hz.eq_or_lt with hz|hz
    · exact remove_double_unit hs hrL hz.symm hk
    · exact remove_factor hs (by simp [hrL]) hz hk

theorem root_integral (h : TailPolynomial a N q) {p : ℤ[X]} (hm : p.Monic)
    (hann : ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0)
    {z : ℂ} (hz : (P).eval z = 0) : IsIntegral ℤ z := by
  have hkill : act (p.map (Int.castRingHom ℂ)) (suffix a N) = 0 := by
    funext n
    rw [act_apply, support_map_of_injective _ Int.cast_injective]
    simp only [coeff_map,Int.coe_castRingHom,suffix,← Nat.add_assoc,Pi.zero_apply]
    exact_mod_cast hann (N+n) (by omega)
  obtain ⟨g,hg⟩ := h.divides hkill
  refine ⟨p,hm,?_⟩
  have hh := congrArg (eval z) hg
  simpa [eval_map,eval_mul,aeval_def,hz] using hh

private theorem conj_root {z y : ℂ} (hz : (P).eval z = 0) (hy : IsConjRoot ℚ z y) :
    (P).eval y = 0 := by
  have hqz : aeval z q = 0 := by simpa [eval_map,aeval_def] using hz
  obtain ⟨g,hg⟩ := minpoly.dvd ℚ z hqz
  have hh : aeval y q = 0 := by rw [hg,map_mul,hy.aeval_eq_zero,zero_mul]
  simpa [eval_map,aeval_def] using hh

/-- Every extra nonzero stable root is excluded in the reciprocal branch,
even for factors having no conjugate equal to the leading root. -/
theorem only_reciprocal_inside (h : TailPolynomial a N q) {p : ℤ[X]} (hm : p.Monic)
    (hann : ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0)
    {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (hs : ∀ n, ‖suffix a N n-A*L^n‖ ≤ K)
    (pair : ∀ w : ℂ, IsConjRoot ℚ L w → w ≠ L → w ≠ L⁻¹ → ‖w‖ = 1)
    {z : ℂ} (hz : (P).eval z = 0) (hne : z ≠ L) (hinv : z ≠ L⁻¹) : ‖z‖ = 1 := by
  have hz0 : z ≠ 0 := by rintro rfl; exact h.zero_not_root hz
  by_cases hc : IsConjRoot ℚ L z
  · exact pair z hc hne hinv
  apply norm_one_of_integral z (h.root_integral hm hann hz) hz0
  intro w hw
  exact h.disk hA hL hs (conj_root hz hw) (by rintro rfl; exact hc hw.symm)

end TailPolynomial
end HarmonicSpectral
