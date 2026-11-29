import Mathlib
/-! Uniform radius and error margins on the complete registered intervals. -/
namespace PrimeReciprocal
private theorem radius_margin {L c lo hi R vmin vmax ε : ℝ}
    (large : lo < -L) (small : -L ≤ hi) (hvmin : 0 < vmin) (hvmax : 0 < vmax)
    (lower : vmin * hi < 1) (upper : 1 ≤ vmax * lo)
    (hR : 0 < R) (radius : vmax < R) (hc : 0 < -c)
    (gap : ε < ((-c)*vmin) * (1-vmax/R)) :
    0 < |L⁻¹|/R ∧ |L⁻¹|/R < 1 ∧ ε * (1-|L⁻¹|/R)⁻¹ < ‖c*L⁻¹‖ := by
  have hLo : 0 < lo := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos hvmax.le h; linarith
  have ln : L < 0 := by linarith
  have ip : 0 < -L := by linarith
  have aa : |L⁻¹| = 1/(-L) := by rw [abs_inv,abs_of_neg ln,one_div]
  have li : vmin < |L⁻¹| := by rw [aa,lt_div_iff₀ ip]; exact (mul_le_mul_of_nonneg_left small hvmin.le).trans_lt lower
  have up : |L⁻¹| < vmax := by rw [aa,div_lt_iff₀ ip];exact upper.trans_lt (mul_lt_mul_of_pos_left large hvmax)
  have lt1 : |L⁻¹|/R < 1 := (div_lt_one hR).2 (up.trans radius)
  refine ⟨div_pos (hvmin.trans li) hR,lt1,?_⟩
  rw [norm_mul,Real.norm_eq_abs,abs_of_neg (by linarith : c<0), Real.norm_eq_abs,
    ← div_eq_mul_inv]
  apply (div_lt_iff₀ (sub_pos.mpr lt1)).2
  apply gap.trans_le
  apply mul_le_mul (mul_le_mul_of_nonneg_left li.le hc.le) _ (sub_nonneg.mpr ((div_lt_one hR).2 radius).le) (mul_nonneg hc.le (abs_nonneg _))
  linarith [div_le_div_of_nonneg_right up.le hR.le]

theorem mod_four_margin (L : ℝ) (lo : -1.370819406 < L) (hi : L ≤ -1.370819405) :
    let c : ℝ := -1.37081940585384451394472258560818825744769147
    0 < |L⁻¹| / 0.74 ∧ |L⁻¹| / 0.74 < 1 ∧
      0.013 * (1-|L⁻¹|/0.74)⁻¹ < ‖c*L⁻¹‖ := by
  apply radius_margin (lo:=1.37081940) (hi:=1.370819406) (vmin:=0.729) (vmax:=0.730)
  all_goals linarith

theorem mod_six_margin (L : ℝ) (lo : -1.24067 < L) (hi : L ≤ -1.24066) :
    let c : ℝ := -1.24066419359798525565542786230683028084161371
    0 < |L⁻¹| / 0.81 ∧ |L⁻¹| / 0.81 < 1 ∧
      0.001 * (1-|L⁻¹|/0.81)⁻¹ < ‖c*L⁻¹‖ := by
  apply radius_margin (lo:=1.24065) (hi:=1.24067) (vmin:=0.805) (vmax:=0.807)
  all_goals linarith

end PrimeReciprocal
#print axioms PrimeReciprocal.mod_four_margin
#print axioms PrimeReciprocal.mod_six_margin
