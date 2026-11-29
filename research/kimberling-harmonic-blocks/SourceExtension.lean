import TailForm
import RegisteredGrowth

namespace HarmonicSpectral
open Filter

/-- The expansion uses the source's unshifted index. In particular, its
integer continuation agrees with the original raw entries on a tail. -/
theorem two_sided_source {a : ℕ → ℕ} {c : ℕ} (hr : Eventual a)
    (hg : HarmonicBlocks.Growth a c) {L : ℝ}
    (hlim : Tendsto (fun n : ℕ => (a (n+2):ℝ)/(a (n+1):ℝ)) atTop (nhds L))
    (hrc : IsConjRoot ℚ (L:ℂ) (L:ℂ)⁻¹)
    (pair : ∀ z : ℂ, IsConjRoot ℚ (L:ℂ) z → z ≠ (L:ℂ) → z ≠ (L:ℂ)⁻¹ → ‖z‖ = 1) :
    ∃ N : ℕ, ∃ t : ℤ → ℤ, ∃ b d : ℂ, ∃ U : Finset ℂ, ∃ f : ℂ → ℂ,
      (∀ z ∈ U, ‖z‖ = 1) ∧ (∀ n ≥ N, t (n:ℤ) = (a n:ℤ)) ∧
      ∀ k : ℤ, (t k:ℂ) = b*(L:ℂ)^k + d*((L:ℂ)⁻¹)^k + ∑ z ∈ U, f z*z^k := by
  obtain ⟨L',C,hL,hC,he,_,_,hq⟩ := hg
  have hLeq := tendsto_nhds_unique hq hlim
  subst L'
  have hpos : 0 < L := by linarith
  let A : ℂ := (C/L:ℝ)
  let K : ℝ := max (2+c:ℝ) ‖(a 0:ℂ)-A‖
  have err (n : ℕ) : ‖((a n:ℤ):ℂ)-A*(L:ℂ)^n‖ ≤ K := by
    cases n with
    | zero => simp [K]
    | succ j =>
      apply le_trans _ (le_max_left _ _)
      have hb := abs_le.mp (he j)
      have heq : (C/L)*L^(j+1)=C*L^j := by rw [pow_succ]; field_simp
      simp only [Int.cast_natCast, A, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,heq]
      exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2,Nat.cast_nonneg (α:=ℝ) c]⟩
  have hL' : 1 < ‖(L:ℂ)‖ := by simpa [Real.norm_eq_abs,abs_of_pos hpos] using (show 1 < L by linarith)
  have hA : A ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hC.ne' hpos.ne')
  obtain ⟨d,g,M,hM⟩ := hr
  have hM' (n : ℕ) (hn : M ≤ n) :
      (((a (n+d):ℕ):ℤ):ℚ) = ∑ j : Fin d, g j * (((a (n+j):ℕ):ℤ):ℚ) := by
    simpa only [Int.cast_natCast] using hM n hn
  obtain ⟨N,_,hw⟩ := two_sided (a:=fun n => (a n:ℤ)) g hM' hA hL' err hrc pair
  exact ⟨N,hw⟩

end HarmonicSpectral
