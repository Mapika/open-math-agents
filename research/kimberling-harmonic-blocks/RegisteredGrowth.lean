import RegisteredChains
import ExponentialGrowth

/-! STATUS: PARTIAL. A common quantitative growth theorem for the literal registered sequences.
The amplitude uses the indexing a(1), a(2), … and the ratio limit uses the unshifted entries. -/
namespace HarmonicBlocks
open Filter

def Growth (a : ℕ → ℕ) (c : ℕ) : Prop := ∃ L C : ℝ, 2 < L ∧ 0 < C ∧
    (∀ n : ℕ, |(a (n+1):ℝ) + c - C*L^n| ≤ 2) ∧
    (∀ n : ℕ, ((a (n+2):ℝ)+c+1)/((a (n+1):ℝ)+c+1) ≤ L ∧
      L ≤ ((a (n+2):ℝ)+c+2)/((a (n+1):ℝ)+c)) ∧
    Tendsto (fun n : ℕ => (a (n+1):ℝ)/L^n) atTop (nhds C) ∧
    Tendsto (fun n : ℕ => (a (n+2):ℝ)/(a (n+1):ℝ)) atTop (nhds L)

theorem Chain.source_growth {a : ℕ → ℕ} {c : ℕ}
    (h : Chain (fun n => a (n+1)+c)) : Growth a c := by
  obtain ⟨L,C,hL,hC,hbounds,herr⟩ := h.bounded_exponential
  simp only [Nat.cast_add] at hbounds herr
  have hp : 0 < L := by linarith
  have hlim : Tendsto (fun n : ℕ => (a (n+1):ℝ)/L^n) atTop (nhds C) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (g := fun n : ℕ => (2+(c:ℝ))/L^n)
    · intro n
      have he := abs_le.mp (herr n)
      have hc : (0:ℝ) ≤ c := by positivity
      have ha : |(a (n+1):ℝ) - C*L^n| ≤ 2 + c := abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩
      have heq : (a (n+1):ℝ)/L^n - C = ((a (n+1):ℝ)-C*L^n)/L^n := by field_simp
      rw [Real.norm_eq_abs,heq,abs_div,abs_of_pos (pow_pos hp n)]
      exact div_le_div_of_nonneg_right ha (pow_pos hp n).le
    · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < L))
  refine ⟨L,C,hL,hC,herr,hbounds,hlim,?_⟩
  have hnext := (hlim.comp (tendsto_add_atTop_nat 1)).mul_const L
  have hr := hnext.div hlim hC.ne'
  have ht : C*L/C = L := by field_simp
  rw [ht] at hr
  apply hr.congr'
  filter_upwards with n
  change ((a (n+2):ℝ)/L^(n+1)*L)/((a (n+1):ℝ)/L^n) = _
  rw [pow_succ]
  by_cases hz : (a (n+1):ℝ) = 0
  · simp [hz]
  · field_simp

theorem registered_growth :
    Growth OMA.S_oeis_a225920.a 5 ∧ Growth OMA.S_oeis_a225921.a 6 ∧
      Growth OMA.S_oeis_a225922.a 7 :=
  ⟨registered_five.source_growth,registered_six.source_growth,registered_seven.source_growth⟩

end HarmonicBlocks
#print axioms HarmonicBlocks.registered_growth
