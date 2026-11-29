import HarmonicSpectrum

namespace HarmonicSpectral
open Polynomial
open scoped BigOperators

theorem remove_double_unit {p : ℂ[X]} {z A L : ℂ} {s : ℕ → ℂ} {K : ℝ}
    (hs : ∀ n, ‖s n-A*L^n‖ ≤ K) (hp : p.eval L = 0) (hz : ‖z‖ = 1)
    (h : act ((X-C z)*((X-C z)*p)) s = 0) : act ((X-C z)*p) s = 0 := by
  let u := act p s
  let v := act (X-C z) u
  have hz0 : z ≠ 0 := by intro hh; simp [hh] at hz
  have h1 (n : ℕ) : v (n+1) = z*v n := by
    have eqn := congrFun ((act_product _ _ _).symm.trans h) n
    rw [act_product,act_linear] at eqn
    exact sub_eq_zero.mp eqn
  have hv (n : ℕ) : v n = z^n * v 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [h1,ih,pow_succ]; ring
  have hu (n : ℕ) : u n = z^n*(u 0+(n:ℂ)*(v 0/z)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := hv n
      change act (X-C z) u n = _ at hh
      rw [act_linear] at hh
      rw [sub_eq_iff_eq_add.mp hh, ih, pow_succ, Nat.cast_succ]
      field_simp
      ring
  obtain ⟨B,hB⟩ := act_bounded p hs hp
  have bound (n : ℕ) : (n:ℝ)*‖v 0/z‖ ≤ B+‖u 0‖ := by
    have hn := hB n
    change ‖u n‖ ≤ B at hn
    rw [hu n,norm_mul,norm_pow,hz,one_pow,one_mul] at hn
    have hd := norm_sub_le (u 0+(n:ℂ)*(v 0/z)) (u 0)
    simpa only [add_sub_cancel_left, norm_mul, Complex.norm_natCast] using hd.trans (add_le_add hn le_rfl)
  have hv0 : v 0 = 0 := by
    by_contra hn
    have hpos := norm_pos_iff.mpr (div_ne_zero hn hz0)
    obtain ⟨n,hn'⟩ := exists_nat_gt ((B+‖u 0‖)/‖v 0/z‖)
    exact (not_lt_of_ge (bound n)) ((div_lt_iff₀ hpos).mp hn')
  rw [act_product]
  funext n
  change v n = 0
  rw [hv,hv0,mul_zero]

end HarmonicSpectral
