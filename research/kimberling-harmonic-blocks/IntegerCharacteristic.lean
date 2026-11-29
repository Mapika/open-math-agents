import NoJordan

namespace HarmonicSpectral
open Polynomial
namespace TailPolynomial

theorem integer_model {a : ℕ → ℤ} {N : ℕ} {q : ℚ[X]} (h : TailPolynomial a N q)
    {p : ℤ[X]} (hm : p.Monic)
    (hann : ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0) :
    ∃ t : ℤ[X], t.Monic ∧ t.map (algebraMap ℤ ℚ) = q := by
  have hk : act (p.map (Int.castRingHom ℂ)) (suffix a N) = 0 := by
    funext n
    rw [act_apply, support_map_of_injective _ Int.cast_injective]
    simp only [coeff_map,Int.coe_castRingHom,suffix,← Nat.add_assoc,Pi.zero_apply]
    exact_mod_cast hann (N+n) (by omega)
  have hd : q ∣ p.map (algebraMap ℤ ℚ) := by
    apply (map_dvd_map' (algebraMap ℚ ℂ)).mp
    rw [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ from Subsingleton.elim _ _]
    exact h.divides hk
  obtain ⟨t,ht⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hm hd
  rw [h.monic.leadingCoeff,C_1,mul_one] at ht
  refine ⟨t,?_,ht⟩
  have hmon : (t.map (algebraMap ℤ ℚ)).Monic := ht ▸ h.monic
  exact (Function.Injective.monic_map_iff (Int.cast_injective : Function.Injective (algebraMap ℤ ℚ))).mpr hmon

end TailPolynomial

private theorem norm_prod_paired {T : Finset ℂ} {L : ℂ}
    (hL : L ∈ T) (hi : L⁻¹ ∈ T) (hne : L ≠ L⁻¹) (h0 : L ≠ 0)
    (h : ∀ z ∈ T, z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1) : (∏ z ∈ T, ‖z‖) = 1 := by
  classical
  have hsub : ∏ z ∈ (T.erase L).erase L⁻¹, ‖z‖ = 1 := by
    apply Finset.prod_eq_one
    intro z hz
    obtain ⟨hz1,hz2,hz3⟩ := by simpa [Finset.mem_erase,and_assoc] using hz
    exact h z hz3 hz2 hz1
  have hi' : L⁻¹ ∈ T.erase L := Finset.mem_erase.mpr ⟨Ne.symm hne,hi⟩
  rw [← Finset.prod_erase_mul _ _ hL, ← Finset.prod_erase_mul _ _ hi',hsub,one_mul,norm_inv]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)

theorem constant_pm_one (p : ℤ[X]) (hp : p.Monic)
    (hn : (p.map (Int.castRingHom ℂ)).roots.Nodup) {L : ℂ} (hL : 1 < ‖L‖)
    (hl : (p.map (Int.castRingHom ℂ)).eval L = 0)
    (hi : (p.map (Int.castRingHom ℂ)).eval L⁻¹ = 0)
    (hb : ∀ z : ℂ, (p.map (Int.castRingHom ℂ)).eval z = 0 → z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1) :
    p.coeff 0 = 1 ∨ p.coeff 0 = -1 := by
  classical
  let M := p.map (Int.castRingHom ℂ)
  have hm : M.Monic := hp.map _
  have h0 : L ≠ 0 := by intro he; norm_num [he] at hL
  have hneq : L ≠ L⁻¹ := by
    intro he
    have he' := congrArg norm he
    rw [norm_inv] at he'
    have ho : ‖L‖⁻¹ < 1 := (inv_lt_one₀ (norm_pos_iff.mpr h0)).mpr hL
    linarith
  have mem (z : ℂ) : z ∈ M.roots.toFinset ↔ M.eval z = 0 := by simp [mem_roots hm.ne_zero,IsRoot]
  have hr := norm_prod_paired ((mem L).mpr hl) ((mem _).mpr hi) hneq h0
    (fun z hz => hb z ((mem z).mp hz))
  have hprod : ‖M.roots.prod‖ = 1 := by
    have hd : (∏ z ∈ M.roots.toFinset, z) = M.roots.prod := by
      simp [Finset.prod_eq_multiset_prod]
      rw [Multiset.dedup_eq_self.mpr (show M.roots.Nodup from hn)]
    rw [← hd]
    simpa [norm_prod] using hr
  have hcoeff := (IsAlgClosed.splits M).coeff_zero_eq_prod_roots_of_monic hm
  have he := congrArg norm hcoeff
  rw [norm_mul,hprod] at he
  have hv : ‖((p.coeff 0 : ℤ):ℂ)‖ = 1 := by simpa [M] using he
  rw [Complex.norm_intCast] at hv
  have hh : |p.coeff 0| = 1 := by exact_mod_cast hv
  exact eq_or_eq_neg_of_abs_eq hh

end HarmonicSpectral
