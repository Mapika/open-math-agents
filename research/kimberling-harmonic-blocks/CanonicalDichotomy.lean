import Reciprocal
import RegisteredGrowth

namespace HarmonicSpectral
open Filter

def Alternatives (L : ℂ) : Prop :=
  (∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → ‖z‖ < 1) ∨
    ((∃ w : ℂ, IsConjRoot ℚ L w ∧ ‖w‖ = 1) ∧ IsConjRoot ℚ L L⁻¹ ∧
      ∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1)

/-- The ratio is the original consecutive-term limit. The same witness obeys all
finite shifted endpoint intervals, and the alternatives use actual Q-conjugacy. -/
def SourceAlternatives (a : ℕ → ℕ) (c : ℕ) : Prop :=
  ∃ L : ℝ, 2 < L ∧
    (∀ n : ℕ, ((a (n+2):ℝ)+c+1)/((a (n+1):ℝ)+c+1) ≤ L ∧
      L ≤ ((a (n+2):ℝ)+c+2)/((a (n+1):ℝ)+c)) ∧
    Tendsto (fun n : ℕ => (a (n+2):ℝ)/(a (n+1):ℝ)) atTop (nhds L) ∧
    IsIntegral ℤ (L:ℂ) ∧ Alternatives L

theorem of_growth {a : ℕ → ℕ} {c : ℕ} (hr : Eventual a) (hg : HarmonicBlocks.Growth a c) :
    SourceAlternatives a c := by
  obtain ⟨L,C,hL,hC,he,hi,_,hq⟩ := hg
  have hpos : 0 < L := by linarith
  have hh (n : ℕ) (hn : 1 ≤ n) :
      ‖(a n : ℂ)-((C/L:ℝ):ℂ)*(L:ℂ)^n‖ ≤ 2+c := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hbound := abs_le.mp (he j)
    have heq : (C/L)*L^(j+1)=C*L^j := by rw [pow_succ]; field_simp
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,heq]
    exact abs_le.mpr ⟨by linarith [hbound.1], by linarith [hbound.2, Nat.cast_nonneg (α:=ℝ) c]⟩
  have hL' : 1 < ‖(L:ℂ)‖ := by simpa [Real.norm_eq_abs,abs_of_pos hpos] using (show 1 < L by linarith)
  have hc' : ((C/L:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hC.ne' hpos.ne')
  obtain ⟨hint,hb⟩ := spectrum hr hc' hL' hh
  exact ⟨L,hL,hi,hq,hint,dichotomy (hint.tower_top : IsIntegral ℚ (L:ℂ)) hL' hb⟩

theorem registered_alternatives :
    ((type_of% @OMA.S_oeis_a225920.main) → SourceAlternatives OMA.S_oeis_a225920.a 5) ∧
    ((type_of% @OMA.S_oeis_a225921.main) → SourceAlternatives OMA.S_oeis_a225921.a 6) ∧
    ((type_of% @OMA.S_oeis_a225922.main) → SourceAlternatives OMA.S_oeis_a225922.a 7) :=
  ⟨fun h => of_growth (source_five h) HarmonicBlocks.registered_growth.1,
   fun h => of_growth (source_six.mp h) HarmonicBlocks.registered_growth.2.1,
   fun h => of_growth (source_seven h) HarmonicBlocks.registered_growth.2.2⟩

end HarmonicSpectral
