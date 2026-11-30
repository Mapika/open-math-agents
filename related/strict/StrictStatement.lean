import StrictCubic

namespace StrictAudit

/-- Independent formulation using the order-theoretic greatest integer and an
arbitrary input sequence. All seeds with a ≥ 2 and a positive multiple b occur. -/
theorem claim (a b : ℤ) (ha : 2 ≤ a) (hb : 0 < b) (hd : a ∣ b)
    (v : ℕ → ℤ) (start : v 0 = a) (second : v 1 = a * b)
    (strict : ∀ n : ℕ, ∀ k : ℤ, k ≤ v (n+2) ↔ (k : ℚ) < (v (n+1) : ℚ)^2 / v n) :
    (∀ n, 0 < v n ∧ v (n+3) = b * v (n+2) - (b/a) * v n) ∧
    (∀ (N : ℕ) (p q : ℚ), ¬ ∀ n ≥ N, (v (n+2) : ℚ) = p * v (n+1) + q * v n) := by
  obtain ⟨m, hm⟩ := hd
  have hmpos : 1 ≤ m := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ a) (by omega : m ≤ 0); omega
  have hdiv : b/a = m := by rw [hm, Int.mul_ediv_cancel_left _ (by omega)]
  have orbit : ∀ n, v n = StrictCubic.orbit a b n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => exact start
    | one => exact second
    | more n h₀ h₁ =>
      have pos := (StrictCubic.positive_cubic a b m ha hmpos hm n).1
      have H (k : ℤ) : k ≤ v (n+2) ↔ k ≤ StrictCubic.orbit a b (n+2) := by
        rw [strict, h₀, h₁, StrictCubic.orbit, StrictCubic.le_strict_update_iff _ _ _ pos]
      exact le_antisymm ((H _).mp le_rfl) ((H _).mpr le_rfl)
  simp only [orbit, hdiv]
  exact ⟨StrictCubic.positive_cubic a b m ha hmpos hm, StrictCubic.no_eventual_order_two a b m ha hmpos hm⟩

example : StrictCubic.orbit 2 2 2 = 7 := by decide
example : StrictCubic.orbit 2 8 2 = 127 := by decide
example : StrictCubic.orbit 2 16 2 = 511 := by decide
#print axioms claim
end StrictAudit
