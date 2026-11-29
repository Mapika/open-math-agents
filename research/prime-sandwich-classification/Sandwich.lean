import OMAStatements.S_oeis_a306861

/-!
# Two families of composite repunit sandwiches

The prime exponents for the first family are Patrick A. Thomas's A296029.
The decimal center 1249 already occurs in Hans Havermann's table.
The second family specializes Chai Wah Wu's repunit product identity
in the comments to A272232. Infinitude of the prime members is a hypothesis.
-/

namespace PrimeSandwich

open OMA.S_oeis_a306861

private theorem rep_identity (k : ℕ) : 9 * repunit k + 1 = 10^k := by
  have h := (show (10 : ℕ) ≡ 1 [MOD 9] by decide).pow k
  have hmod : 10^k % 9 = 1 := by simpa [Nat.ModEq] using h
  have hq := Nat.mod_add_div (10^k) 9
  rw [hmod] at hq
  unfold repunit
  omega

private theorem first_param (m : ℕ) :
    10^(m+3) / 8 - 1 = 125 * 10^m - 1 := by
  rw [pow_add]
  norm_num
  omega

theorem first_width (d : ℕ) (hd : 3 ≤ d) :
    (Nat.digits 10 (10^d / 8 - 1)).length = d := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 3 m, first_param]
  have hx : 0 < (10:ℕ)^m := by positivity
  have hl := (Nat.lt_digits_length_iff (b := 10) (k := m+2) (by decide)
    (125 * 10^m - 1)).2 (by rw [pow_add]; norm_num; omega)
  have hu := (Nat.digits_length_le_iff (b := 10) (k := m+3) (by decide)
    (125 * 10^m - 1)).2 (by rw [pow_add]; norm_num; omega)
  omega

theorem first_factor (d k : ℕ) (hd : 3 ≤ d) :
    wrap k (10^d / 8 - 1) =
      (8 * repunit k + 1) * (10^d / 8 * 10^k - 1) := by
  rw [wrap, first_width d hd, pow_add]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 3 m, pow_add]
  norm_num
  have hdiv : (10:ℕ)^m * 1000 / 8 = 125 * 10^m := by omega
  rw [hdiv, ← rep_identity k]
  have hm : 0 < (10:ℕ)^m := by positivity
  have hA : 1 ≤ 125 * 10^m := by omega
  have hB : 1 ≤ (125 * 10^m) * (9 * repunit k + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  zify [hA,hB]
  ring

theorem first_composite (d k : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k) :
    ¬(wrap k (10^d / 8 - 1)).Prime := by
  rw [first_factor d k hd]
  have hpow : 10 ≤ (10:ℕ)^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have he := rep_identity k
  apply Nat.not_prime_mul (by omega)
  have hlarge : 1000 ≤ (10:ℕ)^d := by
    exact Nat.pow_le_pow_right (by decide : 0 < 10) hd
  have h := Nat.mul_le_mul (show 125 ≤ 10 ^ d / 8 by omega) hpow
  omega

theorem tenth_width (e : ℕ) :
    (Nat.digits 10 (10^e+1)).length = e+1 := by
  have hx : 0 < (10:ℕ)^e := by positivity
  have hl := (Nat.lt_digits_length_iff (b := 10) (k := e) (by decide)
    (10^e+1)).2 (by omega)
  have hu := (Nat.digits_length_le_iff (b := 10) (k := e+1) (by decide)
    (10^e+1)).2 (by rw [pow_succ]; omega)
  omega

theorem tenth_factor (e k : ℕ) :
    wrap k (10^e+1) = (10^e * 10^k+1) * repunit (k+1) := by
  rw [wrap, tenth_width e, pow_add, pow_succ]
  have h := rep_identity (k+1)
  rw [pow_succ, ← rep_identity k] at h
  have hr : repunit (k+1) = 10 * repunit k + 1 := by omega
  rw [hr, ← rep_identity k]
  ring

theorem tenth_composite (e k : ℕ) (hk : 1 ≤ k) :
    ¬(wrap k (10^e+1)).Prime := by
  rw [tenth_factor e k]
  have hx : 0 < 10^e * (10:ℕ)^k := by positivity
  have hpow : 100 ≤ (10:ℕ)^(k+1) := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ k+1 by omega)
  have hR := rep_identity (k+1)
  exact Nat.not_prime_mul (by omega) (by omega)

theorem from_thomas
    (prime_indices : {d : ℕ | Nat.Prime (10^d / 8 - 1)}.Infinite) :
    type_of% @OMA.S_oeis_a306861.main := by
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨d,hp,hd⟩ := Set.infinite_iff_exists_gt.mp prime_indices (n+3)
  refine ⟨10^d/8-1, ⟨hp, fun k hk => first_composite d k (by omega) hk⟩, ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ d by omega)
  rw [Nat.add_comm 3 m, first_param]
  have h : m < (10:ℕ)^m := Nat.lt_pow_self (by decide)
  omega

theorem from_decimal_powers
    (prime_indices : {e : ℕ | Nat.Prime (10^e+1)}.Infinite) :
    type_of% @OMA.S_oeis_a306861.main := by
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨e,hp,he⟩ := Set.infinite_iff_exists_gt.mp prime_indices (n+1)
  refine ⟨10^e+1, ⟨hp, fun k hk => tenth_composite e k hk⟩, ?_⟩
  have h : e < (10:ℕ)^e := Nat.lt_pow_self (by decide)
  omega

end PrimeSandwich
