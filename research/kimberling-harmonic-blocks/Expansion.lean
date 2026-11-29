import HarmonicSpectrum

namespace HarmonicSpectral
open Polynomial

private theorem expand_set (T : Finset ℂ) (s : ℕ → ℂ)
    (hh : act (∏ z ∈ T, (X-C z)) s = 0) :
    ∃ f : ℂ → ℂ, ∀ n, s n = ∑ z ∈ T, f z*z^n := by
  classical
  induction T using Finset.induction_on generalizing s with
  | empty =>
    have hz : s = 0 := by simpa [act] using hh
    exact ⟨fun _ => 0,by simp [hz]⟩
  | @insert z T hz ih =>
    let r := act (X-C z) s
    have hr : act (∏ w ∈ T, (X-C w)) r = 0 := by
      simpa [Finset.prod_insert hz, mul_comm (X-C z),act_product,r] using hh
    obtain ⟨g,hg⟩ := ih r hr
    let g' (w : ℂ) := g w/(w-z)
    let S (n : ℕ) := ∑ w ∈ T, g' w*w^n
    have hd (n : ℕ) : S (n+1) - z*S n = r n := by
      rw [hg]
      dsimp only [S]
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro w hw
      have hne : w-z ≠ 0 := sub_ne_zero.mpr (fun he => hz (he ▸ hw))
      dsimp only [g']
      rw [pow_succ]
      field_simp
    have recn (n : ℕ) : s n-S n = z^n * (s 0-S 0) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hh := hd n
        change _ = act (X-C z) s n at hh
        rw [act_linear] at hh
        rw [pow_succ', mul_assoc, ← ih]
        linear_combination -hh
    refine ⟨fun w => if w=z then s 0-S 0 else g' w,?_⟩
    intro n
    rw [Finset.sum_insert hz]
    simp only [ite_true]
    have he : (∑ w ∈ T, (if w=z then s 0-S 0 else g' w)*w^n) = S n := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [if_neg (fun eq : w = z => hz (eq ▸ hw))]
    rw [he,mul_comm]
    exact sub_eq_iff_eq_add.mp (recn n)

/-- Exact full exponential expansion; no polynomial-in-n coefficient is present. -/
theorem expand_roots (p : ℂ[X]) (hp : p.Monic) (hn : p.roots.Nodup) (s : ℕ → ℂ)
    (hh : act p s = 0) : ∃ f : ℂ → ℂ, ∀ n, s n = ∑ z ∈ p.roots.toFinset, f z*z^n := by
  apply expand_set _ s
  convert hh using 2
  have he := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
  simpa [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn] using he.symm

end HarmonicSpectral
