import OMAStatements.S_oeis_a385495

open OMA.S_oeis_a385495

/-- The catalogue's real series is the real value of Mathlib's analytic zeta minus one. -/
theorem zetaTail_eq_riemannZeta {n : ℕ} (hn : 2 ≤ n) :
    zetaTail n = (riemannZeta n).re - 1 := by
  let a (j : ℕ) : ℝ := ((j : ℝ)⁻¹) ^ n
  have hexp : -(n : ℝ) < -1 := by exact_mod_cast (show -(n : ℤ) < -1 by omega)
  have ha : Summable a := (Real.summable_nat_rpow.mpr hexp).congr fun j => by simp [a, inv_pow]
  have hz : riemannZeta n = ((∑' j : ℕ, a j : ℝ) : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one (by omega), Complex.ofReal_tsum]
    apply tsum_congr
    intro j
    simp [a, inv_pow, one_div]
  have h0 : n ≠ 0 := by omega
  have split := ha.sum_add_tsum_nat_add 2
  simp [Finset.sum_range_succ, a, h0] at split
  rw [hz, Complex.ofReal_re]
  change (∑' j : ℕ, a (j + 2)) = _ 
  apply eq_sub_of_add_eq
  convert split using 1 <;> simp [a, add_comm]
