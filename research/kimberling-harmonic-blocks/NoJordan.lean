import RootConstraints

namespace HarmonicSpectral
open Polynomial

private theorem double_iff (f : ℂ[X]) (z : ℂ) :
    (X-C z)^2 ∣ f ↔ f.eval z = 0 ∧ f.derivative.eval z = 0 := by
  constructor
  · rintro ⟨p,hp⟩
    simp [hp,derivative_mul,derivative_pow]
  · rintro ⟨h,h'⟩
    obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr h
    have hp' : p.eval z = 0 := by simpa [hp,derivative_mul] using h'
    obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hp'
    exact ⟨r,by rw [hp,hr,pow_two,mul_assoc]⟩

private theorem pass_root (q : ℚ[X]) {z w : ℂ} (h : IsConjRoot ℚ z w)
    (hz : (q.map (algebraMap ℚ ℂ)).eval z = 0) :
    (q.map (algebraMap ℚ ℂ)).eval w = 0 := by
  have hr : aeval z q = 0 := by simpa [eval_map,aeval_def] using hz
  obtain ⟨g,hg⟩ := minpoly.dvd ℚ z hr
  have hq : aeval w q = 0 := by rw [hg,map_mul,h.aeval_eq_zero,zero_mul]
  simpa [eval_map,aeval_def] using hq

theorem TailPolynomial.nodup {a : ℕ → ℤ} {N : ℕ} {q : ℚ[X]}
    (h : TailPolynomial a N q) {p : ℤ[X]} (hm : p.Monic)
    (hann : ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0)
    {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (hs : ∀ n, ‖suffix a N n-A*L^n‖ ≤ K) (hrecip : IsConjRoot ℚ L L⁻¹)
    (pair : ∀ w : ℂ, IsConjRoot ℚ L w → w ≠ L → w ≠ L⁻¹ → ‖w‖ = 1) :
    (q.map (algebraMap ℚ ℂ)).roots.Nodup := by
  classical
  let M := q.map (algebraMap ℚ ℂ)
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  change M.roots.count z ≤ 1
  rw [count_roots]
  by_contra! hm'
  have hd : (X-C z)^2 ∣ M :=
    (pow_dvd_pow (X-C z) (by omega : 2 ≤ rootMultiplicity z M)).trans (M.pow_rootMultiplicity_dvd z)
  by_cases hz : z=L⁻¹
  · have hh := (double_iff M z).mp hd
    subst z
    apply h.simple_outside hA hL hs hL.le
    rw [double_iff]
    refine ⟨pass_root q hrecip.symm hh.1,?_⟩
    simpa [M, derivative_map] using pass_root q.derivative hrecip.symm (by simpa [M,derivative_map] using hh.2)
  · by_cases he : z=L
    · exact h.simple_outside hA hL hs (he ▸ hL.le) hd
    · have hn := h.only_reciprocal_inside hm hann hA hL hs pair ((double_iff M z).mp hd).1 he hz
      exact h.simple_outside hA hL hs hn.ge hd

end HarmonicSpectral
