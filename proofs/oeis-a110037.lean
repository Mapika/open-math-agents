import OMAStatements.S_oeis_a110037
import Mathlib

open OMA.S_oeis_a110037

namespace OMA.A110037Proof

theorem c_zero : c 0 = 1 := by rw [c]

theorem c_one : c 1 = 1 := by rw [c]

theorem c_even (m : ℕ) : c (2 * m + 2) = c (2 * m + 1) + c (m + 1) - 1 := by
  rw [c, if_pos (by omega), show (2 * m + 2) / 2 = m + 1 by omega]

theorem c_odd (m : ℕ) : c (2 * m + 3) = c (2 * m + 2) + 1 := by
  rw [show 2 * m + 3 = (2 * m + 1) + 2 by ring, c, if_neg (by omega)]

theorem c_pos : ∀ n, 1 ≤ c n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [c_zero]
    · rw [c_one]
    · obtain ⟨m, h | h⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩ <;> subst h
      · rw [c_even]
        have := ih (2 * m + 1) (by omega)
        have := ih (m + 1) (by omega)
        omega
      · rw [c_odd]
        omega

/-- `c (2m+2) = c (2m) + c (m+1)` for `m ≥ 1`. -/
theorem c_even' (m : ℕ) (hm : 1 ≤ m) : c (2 * m + 2) = c (2 * m) + c (m + 1) := by
  have h1 := c_odd (m - 1)
  rw [show 2 * (m - 1) + 3 = 2 * m + 1 by omega, show 2 * (m - 1) + 2 = 2 * m by omega] at h1
  rw [c_even, h1]
  have := c_pos (m + 1)
  omega

theorem c_odd' (m : ℕ) (hm : 1 ≤ m) : c (2 * m + 1) = c (2 * m) + 1 := by
  have h1 := c_odd (m - 1)
  rwa [show 2 * (m - 1) + 3 = 2 * m + 1 by omega, show 2 * (m - 1) + 2 = 2 * m by omega] at h1

theorem t_one : t 1 = 0 := by rw [t, dif_pos (by omega)]

theorem t_m4_2 (n : ℕ) (h : 2 ≤ n) (h4 : n % 4 = 2) : t n = 0 := by
  rw [t, dif_neg (by omega), dif_pos h4]

theorem t_m4_0 (n : ℕ) (h : 2 ≤ n) (h4 : n % 4 = 0) : t n = 1 := by
  rw [t, dif_neg (by omega), dif_neg (by omega), if_pos h4]

theorem t_m8_7 (n : ℕ) (h : 2 ≤ n) (h8 : n % 8 = 7) : t n = 0 := by
  rw [t, dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos h8]

theorem t_m8_3 (n : ℕ) (h : 2 ≤ n) (h8 : n % 8 = 3) : t n = 1 := by
  rw [t, dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos h8]

theorem t_m16_13 (n : ℕ) (h : 2 ≤ n) (h16 : n % 16 = 13) : t n = 0 := by
  rw [t, dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos h16]

theorem t_m16_5 (n : ℕ) (h : 2 ≤ n) (h16 : n % 16 = 5) : t n = 1 := by
  rw [t, dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos h16]

theorem t_rec (n : ℕ) (h : 2 ≤ n) (h8 : n % 8 = 1) : t n = t (n / 2 + 1) := by
  rw [t, dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem t_le : ∀ n, t n ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n ≤ 1 ∨ 2 ≤ n by omega) with h | h
    · rw [t, dif_pos h]; omega
    · rcases (show n % 4 = 2 ∨ n % 4 = 0 ∨ n % 8 = 7 ∨ n % 8 = 3 ∨ n % 16 = 13 ∨
          n % 16 = 5 ∨ n % 8 = 1 by omega) with h' | h' | h' | h' | h' | h' | h'
      · rw [t_m4_2 n h h']; omega
      · rw [t_m4_0 n h h']
      · rw [t_m8_7 n h h']; omega
      · rw [t_m8_3 n h h']
      · rw [t_m16_13 n h h']; omega
      · rw [t_m16_5 n h h']
      · rw [t_rec n h h']
        exact ih _ (by omega)

theorem t_even (m : ℕ) (hm : 1 ≤ m) : t (2 * m) = (m + 1) % 2 := by
  rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h | h
  · rw [t_m4_0 _ (by omega) (by omega)]; omega
  · rw [t_m4_2 _ (by omega) (by omega)]; omega

theorem t_4k3 (k : ℕ) : t (4 * k + 3) = (k + 1) % 2 := by
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h
  · rw [t_m8_3 _ (by omega) (by omega)]; omega
  · rw [t_m8_7 _ (by omega) (by omega)]; omega

theorem t_4k1 (k : ℕ) : t (4 * k + 1) = t (2 * k + 1) := by
  rcases (show k = 0 ∨ (1 ≤ k ∧ k % 2 = 0) ∨ k % 2 = 1 by omega) with h | ⟨h1, h⟩ | h
  · subst h; rfl
  · rw [t_rec _ (by omega) (by omega), show (4 * k + 1) / 2 + 1 = 2 * k + 1 by omega]
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    rw [show 2 * (2 * j + 1) + 1 = 4 * j + 3 by ring, t_4k3]
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hj | hj
    · rw [t_m16_5 _ (by omega) (by omega)]; omega
    · rw [t_m16_13 _ (by omega) (by omega)]; omega

/-- The key parity relation: `t (2m+1) + [m even] + c (2m)` is even. -/
theorem key : ∀ m, (t (2 * m + 1) + (m + 1) % 2 + c (2 * m)) % 2 = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m'
    · rw [t_one, c_zero]
    · show (t 3 + (0 + 1 + 1) % 2 + c 2) % 2 = 0
      have h2 : c 2 = 1 := by
        have h := c_even 0
        norm_num [c_one] at h
        exact h
      rw [t_m8_3 3 (by omega) (by omega), h2]
    · have hm1 := ih (m' + 1) (by omega)
      have hce := c_even' (m' + 1) (by omega)
      have g1 := congrArg c (show 2 * (m' + 1) + 2 = 2 * (m' + 1 + 1) by ring)
      rcases (show m' % 2 = 0 ∨ m' % 2 = 1 by omega) with hp | hp
      · obtain ⟨j, rfl⟩ : ∃ j, m' = 2 * j := ⟨m' / 2, by omega⟩
        have hk := ih (j + 1) (by omega)
        have e1 : t (2 * (2 * j + 1 + 1) + 1) = t (2 * (j + 1) + 1) := by
          rw [show 2 * (2 * j + 1 + 1) + 1 = 4 * (j + 1) + 1 by ring, t_4k1]
        have e2 : t (2 * (2 * j + 1) + 1) = (j + 1) % 2 := by
          rw [show 2 * (2 * j + 1) + 1 = 4 * j + 3 by ring, t_4k3]
        have g2 := congrArg c (show 2 * j + 1 + 1 = 2 * (j + 1) by ring)
        omega
      · obtain ⟨j, rfl⟩ : ∃ j, m' = 2 * j + 1 := ⟨m' / 2, by omega⟩
        have hk := ih (j + 1) (by omega)
        have hco := c_odd' (j + 1) (by omega)
        have e1 : t (2 * (2 * j + 1 + 1 + 1) + 1) = (j + 1 + 1) % 2 := by
          rw [show 2 * (2 * j + 1 + 1 + 1) + 1 = 4 * (j + 1) + 3 by ring, t_4k3]
        have e2 : t (2 * (2 * j + 1 + 1) + 1) = t (2 * (j + 1) + 1) := by
          rw [show 2 * (2 * j + 1 + 1) + 1 = 4 * (j + 1) + 1 by ring, t_4k1]
        have g2 := congrArg c (show 2 * j + 1 + 1 + 1 = 2 * (j + 1) + 1 by ring)
        omega

end OMA.A110037Proof

open OMA.A110037Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a110037.main := by
  intro n hn
  obtain ⟨m, h | h⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩ <;> subst h
  · have hm : 1 ≤ m := by omega
    have hk := key m
    have ht := t_le (2 * m + 1)
    have he := t_even m hm
    unfold a
    rw [show 2 * m / 2 = m by omega, he]
    rcases Nat.even_or_odd m with hp | hp
    · rw [hp.neg_one_pow]
      have : m % 2 = 0 := Nat.even_iff.mp hp
      omega
    · rw [hp.neg_one_pow]
      have : m % 2 = 1 := Nat.odd_iff.mp hp
      omega
  · have hm : 1 ≤ m := by omega
    have hk := key m
    have ht := t_le (2 * m + 1)
    have he := t_even (m + 1) (by omega)
    have hco := c_odd' m hm
    unfold a
    rw [show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, he, hco]
    rcases Nat.even_or_odd m with hp | hp
    · rw [hp.neg_one_pow]
      have : m % 2 = 0 := Nat.even_iff.mp hp
      omega
    · rw [hp.neg_one_pow]
      have : m % 2 = 1 := Nat.odd_iff.mp hp
      omega
