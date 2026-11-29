import IntegerCharacteristic
import Expansion

namespace HarmonicSpectral
open Polynomial

theorem geometric_recurrence (p : ℤ[X]) (T : Finset ℂ) (f : ℂ → ℂ)
    (h : ∀ z ∈ T, z ≠ 0 ∧ (p.map (Int.castRingHom ℂ)).eval z = 0) (k : ℤ) :
    ∑ i ∈ p.support, (p.coeff i:ℂ) * (∑ z ∈ T, f z * z^(k+(i:ℤ))) = 0 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro z hz
  have he := (h z hz).2
  rw [eval_eq_sum, Polynomial.sum_def, support_map_of_injective _ Int.cast_injective] at he
  simp only [coeff_map,Int.coe_castRingHom] at he
  calc
    _ = (f z*z^k) * ∑ i ∈ p.support, (p.coeff i:ℂ)*z^i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [zpow_add₀ (h z hz).1,zpow_natCast]
      ring
    _ = 0 := by rw [he,mul_zero]

theorem integer_past (p : ℤ[X]) (hp : p.coeff 0 = 1 ∨ p.coeff 0 = -1)
    (s : ℤ → ℂ) (hrec : ∀ k : ℤ, ∑ i ∈ p.support, (p.coeff i:ℂ)*s (k+(i:ℤ)) = 0)
    (h : ∀ n : ℕ, ∃ j : ℤ, s (n:ℤ) = j) :
    ∀ k : ℤ, ∃ j : ℤ, s k = j := by
  classical
  let R := (Int.castRingHom ℂ).range
  have h0 : 0 ∈ p.support := mem_support_iff.mpr (by rcases hp with h|h <;> rw [h] <;> norm_num)
  have hpast : ∀ n : ℕ, ∀ k : ℤ, -(n:ℤ) ≤ k → s k ∈ R := by
    intro n
    induction n with
    | zero =>
      intro k hk
      obtain ⟨j,hj⟩ := h k.toNat
      have he : (k.toNat:ℤ)=k := Int.toNat_of_nonneg (by simpa using hk)
      exact ⟨j,by simpa [he] using hj.symm⟩
    | succ n ih =>
      intro k hk
      have hs : ∑ i ∈ p.support.erase 0, (p.coeff i:ℂ)*s (k+(i:ℤ)) ∈ R := by
        apply R.sum_mem
        intro i hi
        have hh : i ≠ 0 := (Finset.mem_erase.mp hi).1
        exact R.mul_mem ⟨p.coeff i,rfl⟩ (ih _ (by omega))
      have he := hrec k
      rw [← Finset.add_sum_erase _ _ h0] at he
      simp only [Nat.cast_zero,add_zero] at he
      rcases hp with h1|h1
      · rw [h1,Int.cast_one,one_mul] at he
        rw [eq_neg_of_add_eq_zero_left he]
        exact R.neg_mem hs
      · rw [h1,Int.cast_neg,Int.cast_one,neg_one_mul] at he
        have hval := eq_of_neg_add_eq_zero he
        rw [hval]
        exact hs
  intro k
  obtain ⟨j,hj⟩ := hpast (-k).toNat k (by omega)
  exact ⟨j,hj.symm⟩

end HarmonicSpectral
