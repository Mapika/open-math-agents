import Mathlib

/-! An approximate inverse in the algebra of absolutely summable real coefficients. -/
namespace PrimeReciprocal
open PowerSeries Finset

private theorem convolution_bound (F B : PowerSeries ℝ) (N : ℕ)
    (hf : Summable (fun n => ‖coeff n F‖)) :
    ∑ n ∈ range N, ‖coeff n (F*B)‖ ≤ (∑' n, ‖coeff n F‖) * ∑ n ∈ range N, ‖coeff n B‖ := by
  let b (n : ℕ) := if n ∈ range N then ‖coeff n B‖ else 0
  have hb : Summable b := summable_of_ne_finset_zero (s:=range N) (by intro n hn; exact if_neg hn)
  have bnn (n : ℕ) : 0 ≤ b n := by simp [b]; positivity
  let g (k : ℕ) := ∑ ij ∈ antidiagonal k, ‖coeff ij.1 F‖ * b ij.2
  have hnF : Summable (fun n => ‖‖coeff n F‖‖) := by simpa only [norm_norm] using hf
  have hnB : Summable (fun n => ‖b n‖) := by simpa only [Real.norm_eq_abs,abs_of_nonneg (bnn _)] using hb
  have hg : Summable g :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hnF hnB).of_norm
  have gn (n : ℕ) : 0 ≤ g n := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (bnn _)
  calc
    _ ≤ ∑ n ∈ range N, g n := by
      apply sum_le_sum
      intro n hn
      rw [coeff_mul]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro ij hij
      have h : ij.1 + ij.2 = n := by simpa using hij
      have m : ij.2 ∈ range N := by have := mem_range.mp hn; apply mem_range.mpr; omega
      simp only [b,if_pos m,norm_mul,le_refl]
    _ ≤ ∑' n, g n := hg.sum_le_tsum _ (fun n _ => gn n)
    _ = _ := by
      rw [show (∑' n, g n) = (∑' n, ‖coeff n F‖) * ∑' n, b n from
        (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnF hnB).symm]
      congr 1
      rw [tsum_eq_sum (s:=range N) (by intro n hn; exact if_neg hn)]
      exact sum_congr rfl fun n hn => if_pos hn

/-- The multiplier and its residual from 1 certify absolute convergence of a formal inverse. -/
theorem summable_inverse_of_approximation (D H : PowerSeries ℝ)
    (dc : constantCoeff D ≠ 0) (hh : Summable (fun n => ‖coeff n H‖))
    (he : Summable (fun n => ‖coeff n (1-H*D)‖))
    (small : (∑' n, ‖coeff n (1-H*D)‖) < 1) :
    ∃ U : PowerSeries ℝ, D*U = 1 ∧ Summable (fun n => ‖coeff n U‖) := by
  let U := D⁻¹
  let E := 1-H*D
  have prod : D*U = 1 := PowerSeries.mul_inv_cancel _ dc
  have fixed : U = H + E*U := by dsimp [E]; rw [sub_mul,one_mul,mul_assoc,prod,mul_one]; ring
  refine ⟨U,prod,?_⟩
  apply summable_of_sum_range_le (c := (∑' n, ‖coeff n H‖)/(1-∑' n, ‖coeff n E‖)) (fun _ => norm_nonneg _)
  intro N
  have hsum : (∑ n ∈ range N, ‖coeff n U‖) ≤
      (∑' n, ‖coeff n H‖) + (∑' n, ‖coeff n E‖) * ∑ n ∈ range N, ‖coeff n U‖ := calc
    _ ≤ ∑ n ∈ range N, (‖coeff n H‖+‖coeff n (E*U)‖) := by
      apply sum_le_sum
      intro n _
      nth_rw 1 [fixed]
      rw [map_add]
      exact norm_add_le _ _
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add (hh.sum_le_tsum _ (fun _ _ => norm_nonneg _)) (convolution_bound E U N he)
  apply (le_div_iff₀ (by exact sub_pos.mpr small)).2
  linarith

end PrimeReciprocal
#print axioms PrimeReciprocal.summable_inverse_of_approximation
