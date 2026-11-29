import Mathlib

namespace HarmonicSpectral
open Polynomial

private theorem prod_norm_small (T : Multiset ℂ) (hT : ∀ u ∈ T, ‖u‖ ≤ 1) : ‖T.prod‖ ≤ 1 := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons,norm_mul]
    exact mul_le_one₀ (hT _ (Multiset.mem_cons_self ..)) (norm_nonneg _) (ih (fun u hu => hT u (Multiset.mem_cons_of_mem hu)))

/-- A nonzero algebraic integer cannot have all conjugates in the closed disk
and even one conjugate in the open disk. -/
theorem norm_one_of_integral (z : ℂ) (hz : IsIntegral ℤ z) (hne : z ≠ 0)
    (hb : ∀ u : ℂ, IsConjRoot ℚ z u → ‖u‖ ≤ 1) : ‖z‖ = 1 := by
  classical
  have hq : IsIntegral ℚ z := hz.tower_top
  let p := (minpoly ℚ z).map (algebraMap ℚ ℂ)
  have hp : p.Monic := (minpoly.monic hq).map _
  have mem (u : ℂ) : u ∈ p.roots ↔ IsConjRoot ℚ z u := (isConjRoot_iff_mem_minpoly_aroots hq).symm
  have hzmem := (mem z).mpr IsConjRoot.refl
  have hrest : ‖(p.roots.erase z).prod‖ ≤ 1 :=
    prod_norm_small _ fun u hu => hb u ((mem u).mp (Multiset.mem_of_mem_erase hu))
  have heq := (IsAlgClosed.splits p).coeff_zero_eq_prod_roots_of_monic hp
  have hnorm : ‖p.coeff 0‖ = ‖p.roots.prod‖ := by rw [heq,norm_mul]; simp
  have hprod : ‖p.roots.prod‖ ≤ ‖z‖ := by
    conv_lhs => rw [← Multiset.cons_erase hzmem,Multiset.prod_cons,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hrest
  have hval : p.coeff 0 = ((minpoly ℤ z).coeff 0 : ℤ) := by
    simp [p,minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz]
  have hne' : (minpoly ℤ z).coeff 0 ≠ 0 := by
    intro hh
    have he := minpoly.coeff_zero_ne_zero hq hne
    apply he
    simp [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz, hh]
  have hint : (1 : ℝ) ≤ ‖p.coeff 0‖ := by
    rw [hval,Complex.norm_intCast]
    have hpos : 0 < |(minpoly ℤ z).coeff 0| := abs_pos.mpr hne'
    have hi : (1:ℤ) ≤ |(minpoly ℤ z).coeff 0| := by omega
    exact_mod_cast hi
  exact (hb z IsConjRoot.refl).antisymm (hint.trans (hnorm.le.trans hprod))

end HarmonicSpectral
