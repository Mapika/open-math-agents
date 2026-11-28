import OMAStatements.S_oeis_a261954
import Mathlib

open OMA.S_oeis_a261954

namespace OMA.A261954Proof

/-- Closed form: `1` at `0`, `9n/2 - 6` for even `n ≥ 2`, `3n` for `n ≡ 1 (mod 4)`,
`3n - 3` for `n ≡ 3 (mod 4)`. -/
def cf (n : ℕ) : ℕ :=
  if n = 0 then 1
  else if n % 2 = 0 then 9 * (n / 2) - 6
  else if n % 4 = 1 then 3 * n else 3 * n - 3

theorem a_cf : ∀ n, a n = cf n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := a_cf n
    show (if (n + 2) % 2 = 0 then 9 * ((n + 2) / 2 - 1) + 3
      else if (n + 2) % 4 = 1 then a n + 9 else a n + 3) = cf (n + 2)
    rw [ih]
    simp only [cf]
    split_ifs <;> first | contradiction | omega

theorem cf_even (m : ℕ) (hm : 1 ≤ m) : cf (2 * m) = 9 * m - 6 := by
  unfold cf; split_ifs <;> first | contradiction | omega

theorem cf_one (k : ℕ) : cf (4 * k + 1) = 12 * k + 3 := by
  unfold cf; split_ifs <;> first | contradiction | omega

theorem cf_three (k : ℕ) : cf (4 * k + 3) = 12 * k + 6 := by
  unfold cf; split_ifs <;> first | contradiction | omega

theorem cf_key (d : ℕ) (hd : 7 ≤ d) : cf d + cf (d - 6) = cf (d - 2) + cf (d - 4) := by
  obtain ⟨k, h | h | h | h⟩ : ∃ k, d = 4 * k + 7 ∨ d = 4 * k + 8 ∨ d = 4 * k + 9 ∨
      d = 4 * k + 10 := ⟨(d - 7) / 4, by omega⟩ <;> subst h
  · rw [show 4 * k + 7 = 4 * (k + 1) + 3 by ring, show 4 * (k + 1) + 3 - 6 = 4 * k + 1 by omega,
      show 4 * (k + 1) + 3 - 2 = 4 * (k + 1) + 1 by omega,
      show 4 * (k + 1) + 3 - 4 = 4 * k + 3 by omega, cf_three, cf_one, cf_one, cf_three]
    omega
  · rw [show 4 * k + 8 = 2 * (2 * k + 4) by ring, show 2 * (2 * k + 4) - 6 = 2 * (2 * k + 1) by omega,
      show 2 * (2 * k + 4) - 2 = 2 * (2 * k + 3) by omega,
      show 2 * (2 * k + 4) - 4 = 2 * (2 * k + 2) by omega, cf_even _ (by omega),
      cf_even _ (by omega), cf_even _ (by omega), cf_even _ (by omega)]
    omega
  · rw [show 4 * k + 9 = 4 * (k + 2) + 1 by ring, show 4 * (k + 2) + 1 - 6 = 4 * k + 3 by omega,
      show 4 * (k + 2) + 1 - 2 = 4 * (k + 1) + 3 by omega,
      show 4 * (k + 2) + 1 - 4 = 4 * (k + 1) + 1 by omega, cf_three, cf_one, cf_one, cf_three]
    omega
  · rw [show 4 * k + 10 = 2 * (2 * k + 5) by ring, show 2 * (2 * k + 5) - 6 = 2 * (2 * k + 2) by omega,
      show 2 * (2 * k + 5) - 2 = 2 * (2 * k + 4) by omega,
      show 2 * (2 * k + 5) - 4 = 2 * (2 * k + 3) by omega, cf_even _ (by omega),
      cf_even _ (by omega), cf_even _ (by omega), cf_even _ (by omega)]
    omega

end OMA.A261954Proof

open OMA.A261954Proof PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a261954.main := by
  refine ⟨?_, ?_⟩
  · rw [show (fun n => (a n : ℚ)) = fun n => (cf n : ℚ) from funext fun n => by rw [a_cf]]
    ext d
    have e1 : ∀ A : PowerSeries ℚ,
        A * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1)) =
          A - A * X ^ 2 - A * X ^ 4 + A * X ^ 6 := by
      intro A; ring
    have e2 : (7 * X ^ 6 + 6 * X ^ 5 + 8 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 :
        PowerSeries ℚ) = C (7 : ℚ) * X ^ 6 + C (6 : ℚ) * X ^ 5 + C (8 : ℚ) * X ^ 4 +
          C (3 : ℚ) * X ^ 3 + C (2 : ℚ) * X ^ 2 + C (3 : ℚ) * X ^ 1 + C (1 : ℚ) * X ^ 0 := by
      rw [show (C (7 : ℚ) : PowerSeries ℚ) = 7 from map_ofNat C 7,
        show (C (6 : ℚ) : PowerSeries ℚ) = 6 from map_ofNat C 6,
        show (C (8 : ℚ) : PowerSeries ℚ) = 8 from map_ofNat C 8,
        show (C (3 : ℚ) : PowerSeries ℚ) = 3 from map_ofNat C 3,
        show (C (2 : ℚ) : PowerSeries ℚ) = 2 from map_ofNat C 2, map_one]
      ring
    rw [e1, e2]
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk]
    rcases (show d ≤ 6 ∨ 7 ≤ d by omega) with hd | hd
    · interval_cases d <;> norm_num [cf]
    · have key : cf d + cf (d - 6) = cf (d - 2) + cf (d - 4) := cf_key d hd
      have keyQ : (cf d : ℚ) + (cf (d - 6) : ℚ) = (cf (d - 2) : ℚ) + (cf (d - 4) : ℚ) := by
        exact_mod_cast key
      have g2 : 2 ≤ d := by omega
      have g4 : 4 ≤ d := by omega
      have g6 : 6 ≤ d := by omega
      have m0 : d ≠ 0 := by omega
      have m1 : d ≠ 1 := by omega
      have m2 : d ≠ 2 := by omega
      have m3 : d ≠ 3 := by omega
      have m4 : d ≠ 4 := by omega
      have m5 : d ≠ 5 := by omega
      have m6 : d ≠ 6 := by omega
      have g1 : 1 ≤ d := by omega
      have g3 : 3 ≤ d := by omega
      have g5 : 5 ≤ d := by omega
      have n1 : d - 1 ≠ 0 := by omega
      have n2 : d - 2 ≠ 0 := by omega
      have n3 : d - 3 ≠ 0 := by omega
      have n4 : d - 4 ≠ 0 := by omega
      have n5 : d - 5 ≠ 0 := by omega
      have n6 : d - 6 ≠ 0 := by omega
      simp [g1, g2, g3, g4, g5, g6, m0, n1, n2, n3, n4, n5, n6,
        coeff_C]
      linarith
  · intro n hn
    rw [a_cf n, a_cf (n - 2), a_cf (n - 4), a_cf (n - 6)]
    have := cf_key n hn
    omega
