import HarmonicSpectrum

namespace HarmonicSpectral
open Polynomial
open scoped ComplexConjugate

private theorem reverse_at {p : ℚ[X]} {z : ℂ} (hz : z ≠ 0) :
    aeval z p.reverse = 0 ↔ aeval z⁻¹ p = 0 := by
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  simpa [aeval_def, invOf_eq_inv] using eval₂_reverse_eq_zero_iff (algebraMap ℚ ℂ) z⁻¹ p

private theorem unit_conj_inv {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ := by
  have hi : Complex.normSq z = 1 := by rw [← Complex.sq_norm,hz]; norm_num
  simp [Complex.inv_def,hi]

/-- A single unit-modulus conjugate makes the entire set of conjugates
invariant under inversion. -/
theorem paired {L w : ℂ} (hL : IsIntegral ℚ L) (hpos : L ≠ 0)
    (hw : IsConjRoot ℚ L w) (hn : ‖w‖ = 1) :
    ∀ z : ℂ, IsConjRoot ℚ L z → IsConjRoot ℚ L z⁻¹ := by
  let p := minpoly ℚ L
  have hw0 : w ≠ 0 := by intro h; simp [h] at hn
  have hcon : IsConjRoot ℚ w (conj w) :=
    isConjRoot_of_algEquiv w (Complex.conjAe.restrictScalars ℚ)
  have hw' : IsConjRoot ℚ L w⁻¹ := by simpa only [unit_conj_inv hn] using hw.trans hcon
  have hwR : aeval w p.reverse = 0 := (reverse_at hw0).mpr hw'.aeval_eq_zero
  obtain ⟨q,hq⟩ := minpoly.dvd ℚ w hwR
  have hwp : minpoly ℚ w = p := hw.symm
  rw [hwp] at hq
  intro z hz
  have hz0 : z ≠ 0 := by intro hh; subst z; exact hpos (by simpa using hz)
  apply isConjRoot_of_aeval_eq_zero hL
  apply (reverse_at hz0).mp
  rw [show (minpoly ℚ L).reverse = p*q from hq, map_mul]
  exact mul_eq_zero_of_left hz.aeval_eq_zero _

/-- The actual Pisot/Salem alternatives, expressed by the moduli of every
conjugate. In the Salem case there is a unit-modulus conjugate, the reciprocal
is conjugate, and all conjugates off the two real candidates have modulus one. -/
theorem dichotomy {L : ℂ} (hi : IsIntegral ℚ L) (hL : 1 < ‖L‖)
    (bound : ∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → ‖z‖ ≤ 1) :
    (∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → ‖z‖ < 1) ∨
    ((∃ w : ℂ, IsConjRoot ℚ L w ∧ ‖w‖ = 1) ∧ IsConjRoot ℚ L L⁻¹ ∧
      ∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1) := by
  by_cases h : ∃ w : ℂ, IsConjRoot ℚ L w ∧ ‖w‖ = 1
  · obtain ⟨w,hw,hn⟩ := h
    have hL0 : L ≠ 0 := by intro hz; norm_num [hz] at hL
    have invs := paired hi hL0 hw hn
    refine Or.inr ⟨⟨w,hw,hn⟩,invs L IsConjRoot.refl,?_⟩
    intro z hz ha hb
    have hz0 : z ≠ 0 := by intro he; subst z; exact hL0 (by simpa using hz)
    have hneq : z⁻¹ ≠ L := by intro e; apply hb; rw [← e,inv_inv]
    have hbound := bound _ (invs z hz) hneq
    rw [norm_inv] at hbound
    exact (bound z hz ha).antisymm ((inv_le_one₀ (norm_pos_iff.mpr hz0)).mp hbound)
  · exact Or.inl fun z hz hn => lt_of_le_of_ne (bound z hz hn) (fun he => h ⟨z,hz,he⟩)

end HarmonicSpectral
