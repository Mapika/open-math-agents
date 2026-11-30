import StrictCubicConverse

namespace StrictAudit

/-- The witness must be an everywhere-positive sequence satisfying the literal
maximal-integer condition for rational quotients and the candidate series. -/
theorem iff_exists (a b : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∃ v : ℕ → ℤ, v 0 = a ∧ v 1 = a*b ∧ (∀ n, 0 < v n) ∧
      (∀ n : ℕ, ∀ k : ℤ, (k : ℚ) < (v (n+1) : ℚ)^2 / v n ↔ k ≤ v (n+2)) ∧
      (1 - PowerSeries.C (b : ℚ)*PowerSeries.X + PowerSeries.C ((b : ℚ)/a)*PowerSeries.X^3)
        * PowerSeries.mk (fun n => (v n : ℚ)) = PowerSeries.C (a : ℚ) - PowerSeries.X^2) ↔
    2 ≤ a ∧ a ∣ b := by
  rw [← StrictCubic.classification a b ha hb]
  constructor
  · rintro ⟨v,h0,h1,hp,hs,hg⟩
    have agree : ∀ n, v n = StrictCubic.orbit a b n := by
      intro n
      induction n using Nat.twoStepInduction with
      | zero => exact h0
      | one => exact h1
      | more n h₀ h₁ =>
        have h (k : ℤ) : k ≤ v (n+2) ↔ k ≤ StrictCubic.orbit a b (n+2) := by
          rw [← hs, StrictCubic.orbit, ← h₀, ← h₁, StrictCubic.le_strict_update_iff _ _ _ (hp n)]
        exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
    have eq := funext agree
    subst v
    exact ⟨hp,hg⟩
  · rintro ⟨hp,hg⟩
    refine ⟨_,rfl,rfl,hp,?_,hg⟩
    intro n k
    exact (StrictCubic.le_strict_update_iff _ _ _ (hp n)).symm

example : StrictCubic.orbit 1 1 2 = 0 := by decide
example : StrictCubic.orbit 1 2 4 = 5 := by decide
#print axioms iff_exists
end StrictAudit
