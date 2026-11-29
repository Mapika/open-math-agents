import Mathlib

/-! A quantitative bound for deflation of a power series at a real root. -/
namespace PrimeReciprocal
open PowerSeries Finset

/-- If the weighted coefficients are absolutely summable, the tails of their
rescaling to the smaller radius are absolutely summable, with an explicit norm bound. -/
theorem weighted_tails (a : ℕ → ℝ) {u : ℝ} (hu : 0 ≤ u) (h1 : u < 1)
    (hs : Summable (fun i => ‖a i‖)) :
    let tail := fun n : ℕ => ∑' i, a (i+(n+1)) * u^(i+(n+1))
    Summable (fun n => ‖tail n‖) ∧
      (∑' n, ‖tail n‖) ≤ (∑' i, ‖a i‖) * (1-u)⁻¹ := by
  intro tail
  let A := ∑' i, ‖a i‖
  have geom := summable_geometric_of_lt_one hu h1
  have bound (n : ℕ) : ‖tail n‖ ≤ A*u^n := by
    have sh : Summable (fun i : ℕ => ‖a (i+(n+1))‖) := (summable_nat_add_iff (n+1)).2 hs
    have p (i : ℕ) : ‖a (i+(n+1))*u^(i+(n+1))‖ ≤ ‖a (i+(n+1))‖ * u^n := by
      rw [norm_mul,show ‖u^(i+(n+1))‖ = u^(i+(n+1)) from Real.norm_of_nonneg (pow_nonneg hu _)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact pow_le_pow_of_le_one hu h1.le (by omega)
    have ss := (sh.mul_right (u^n)).of_nonneg_of_le (fun _ => norm_nonneg _) p
    have sa : (∑' i : ℕ, ‖a (i+(n+1))‖) ≤ A := by
      have split := hs.sum_add_tsum_nat_add (n+1)
      have pos : 0 ≤ ∑ i ∈ range (n+1), ‖a i‖ := sum_nonneg fun _ _ => norm_nonneg _
      exact (le_add_of_nonneg_left pos).trans_eq split
    calc
      _ ≤ _ := norm_tsum_le_tsum_norm ss
      _ ≤ _ := ss.tsum_mono (sh.mul_right (u^n)) p
      _ ≤ _ := by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right sa (pow_nonneg hu _)
  have s := (geom.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _) bound
  refine ⟨s,?_⟩
  simpa [tsum_mul_left,tsum_geometric_of_lt_one hu h1,A] using s.tsum_mono (geom.mul_left A) bound

end PrimeReciprocal
#print axioms PrimeReciprocal.weighted_tails
