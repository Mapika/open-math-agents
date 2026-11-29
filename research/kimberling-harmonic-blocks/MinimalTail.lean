import HarmonicSpectrum

namespace HarmonicSpectral
open Polynomial

def suffix (a : ℕ → ℤ) (N n : ℕ) : ℂ := a (N+n)

structure TailPolynomial (a : ℕ → ℤ) (N : ℕ) (q : ℚ[X]) : Prop where
  monic : q.Monic
  kills : act (q.map (algebraMap ℚ ℂ)) (suffix a N) = 0
  least : ∀ k ≥ N, ∀ p : ℂ[X], p.Monic → act p (suffix a k) = 0 → q.natDegree ≤ p.natDegree

theorem choose_tail {a : ℕ → ℤ} {M : ℕ} {p : ℤ[X]}
    (hp : p.Monic) (ha : ∀ n ≥ M, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0) :
    ∃ N ≥ M, ∃ q : ℚ[X], TailPolynomial a N q := by
  classical
  let good (d : ℕ) := ∃ N ≥ M, ∃ r : ℂ[X], r.Monic ∧ r.natDegree = d ∧ act r (suffix a N) = 0
  have hex : ∃ d, good d := by
    refine ⟨_,M,le_rfl,p.map (Int.castRingHom ℂ),hp.map _,rfl,?_⟩
    funext n
    rw [act_apply,support_map_of_injective _ Int.cast_injective]
    simp only [coeff_map,Int.coe_castRingHom,suffix,← Nat.add_assoc,Pi.zero_apply]
    exact_mod_cast ha (M+n) (by omega)
  obtain ⟨N,hN,r,hr,hd,hkills⟩ := Nat.find_spec hex
  obtain ⟨q,hq,hqd,hh⟩ := rational_annihilator (fun i => a (N+i)) r hr hkills
  refine ⟨N,hN,q,hq,hh,?_⟩
  intro k hk f hf hann
  rw [hqd,hd]
  exact Nat.find_min' hex ⟨k,hN.trans hk,f,hf,rfl,hann⟩

namespace TailPolynomial
variable {a : ℕ → ℤ} {N : ℕ} {q : ℚ[X]}

theorem divides (h : TailPolynomial a N q) {f : ℂ[X]} (hf : act f (suffix a N) = 0) :
    q.map (algebraMap ℚ ℂ) ∣ f := by
  classical
  let p := q.map (algebraMap ℚ ℂ)
  have hm : p.Monic := h.monic.map _
  have hmod : act (f %ₘ p) (suffix a N) = 0 := by
    rw [modByMonic_eq_sub_mul_div, mul_comm p]
    simp only [act,map_sub,LinearMap.sub_apply,map_mul,Module.End.mul_apply]
    change act f (suffix a N) - (aeval forward (f /ₘ p)) (act p (suffix a N)) = _
    rw [hf,h.kills,map_zero,sub_zero]
  apply (modByMonic_eq_zero_iff_dvd hm).mp
  by_contra hn
  let r := f %ₘ p
  have hr : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hmon : (C (r.leadingCoeff)⁻¹*r).Monic := by
    change _ = 1
    simp [leadingCoeff_mul,hr]
  have hdeg := h.least N le_rfl _ hmon (by rw [act_product,hmod]; exact map_zero _)
  have dh : (C (r.leadingCoeff)⁻¹*r).natDegree = r.natDegree := by rw [natDegree_mul (C_ne_zero.mpr (inv_ne_zero hr)) hn, natDegree_C, zero_add]
  rw [dh,← natDegree_map_eq_of_injective (f := algebraMap ℚ ℂ) Rat.cast_injective q] at hdeg
  exact (not_lt_of_ge hdeg) (natDegree_lt_natDegree hn (degree_modByMonic_lt _ hm))

theorem zero_not_root (h : TailPolynomial a N q) : (q.map (algebraMap ℚ ℂ)).eval 0 ≠ 0 := by
  let p := q.map (algebraMap ℚ ℂ)
  have hm : p.Monic := h.monic.map _
  intro hzero
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hzero
  have hmon : r.Monic := by
    have hl : p.leadingCoeff = 1 := hm
    change r.leadingCoeff=1
    simpa [p,hr,leadingCoeff_mul] using hl
  have hh : act r (suffix a (N+1)) = 0 := by
    funext n
    have hh := congrFun h.kills n
    rw [hr,act_product,act_linear] at hh
    simpa [act_apply,suffix,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
  have he := h.least (N+1) (by omega) r hmon hh
  have hd := congrArg natDegree hr
  rw [natDegree_map_eq_of_injective Rat.cast_injective,natDegree_mul (X_sub_C_ne_zero _) hmon.ne_zero,natDegree_X_sub_C] at hd
  omega

end TailPolynomial
end HarmonicSpectral
