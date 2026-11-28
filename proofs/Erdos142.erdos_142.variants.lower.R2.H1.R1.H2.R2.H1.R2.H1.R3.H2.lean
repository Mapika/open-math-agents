import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3
import Mathlib

/-
The Cauchy-Schwarz lower bound for the additive energy, |A|^4 ≤ |A + A| E(A), which is
Mathlib's `Finset.le_card_add_mul_addEnergy`; squaring it and inserting the hypothesis
|A + A|^2 ≤ N |A| gives |A|^8 ≤ N |A| E(A)^2. A textbook inequality, nothing new.
-/

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3.H2 := by
  intro N A h
  have hS : (A ×ˢ A).image (fun p : ℕ × ℕ => p.1 + p.2) = A + A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_add, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
  rw [hS] at h
  have hen := Finset.addEnergy_eq_card_filter A A
  rw [← hen]
  have key := Finset.le_card_add_mul_addEnergy A A
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · simp [h0]
  · have h8 : A.card * A.card ^ 7 ≤ A.card * (N * Finset.addEnergy A A ^ 2) := by
      calc A.card * A.card ^ 7 = (A.card ^ 2 * A.card ^ 2) ^ 2 := by ring
        _ ≤ ((A + A).card * Finset.addEnergy A A) ^ 2 := Nat.pow_le_pow_left key 2
        _ = (A + A).card ^ 2 * Finset.addEnergy A A ^ 2 := by ring
        _ ≤ (N * A.card) * Finset.addEnergy A A ^ 2 := Nat.mul_le_mul_right _ h
        _ = A.card * (N * Finset.addEnergy A A ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left h8 hpos
