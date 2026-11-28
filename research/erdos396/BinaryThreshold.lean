import Mathlib

/-!
# Least possible endpoint in the 2-adic test for Erdős 396
Legendre's formula and Lucas' theorem determine this local minimum exactly.
-/

namespace Erdos396Window

private def val (n : ℕ) := n.centralBinom.factorization 2

private theorem factorial_balance (n : ℕ) : val n + n.factorial.factorization 2 = n := by
  have he := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n = n by omega] at he
  have hc : (2*n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hf := congrArg (fun x : ℕ => x.factorization 2) he
  simp only [Nat.factorization_mul (mul_ne_zero hc n.factorial_ne_zero) n.factorial_ne_zero,
    Nat.factorization_mul hc n.factorial_ne_zero, Finsupp.coe_add, Pi.add_apply,
    Nat.factorization_factorial_mul Nat.prime_two] at hf
  change ((2*n).choose n).factorization 2 + n.factorial.factorization 2 = n
  omega

private theorem val_even (n : ℕ) : val (2*n) = val n := by
  have he := factorial_balance (2*n)
  rw [Nat.factorization_factorial_mul Nat.prime_two] at he
  have h₂ := factorial_balance n
  omega

private theorem val_odd (n : ℕ) : val (2*n+1) = val n + 1 := by
  have he := factorial_balance (2*n+1)
  have hodd : ¬ 2 ∣ 2*n+1 := by omega
  rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
    Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hodd,
    Nat.factorization_factorial_mul Nat.prime_two] at he
  have h₂ := factorial_balance n
  omega

private theorem pow_val_le (n : ℕ) : 2^(val n) ≤ n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n; decide +kernel
    have ht := ih (n/2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · conv_lhs => rw [show n = 2*(n/2) by omega, val_even]
      omega
    · conv_lhs => rw [show n = 2*(n/2)+1 by omega, val_odd, pow_succ]
      omega

private theorem val_mersenne (a : ℕ) : val (2^a-1) = a := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    have hpos : 0 < 2^a := by positivity
    rw [show 2^(a+1)-1 = 2*(2^a-1)+1 by rw [pow_succ]; omega, val_odd, ih]

private theorem mersenne_choose {a k : ℕ} (hk : k < 2^a) :
    (2^a-1).choose k ≡ 1 [MOD 2] := by
  induction a generalizing k with
  | zero =>
    have he : k = 0 := by simpa using hk
    subst k
    decide
  | succ a ih =>
    let n := 2^(a+1)-1
    have hp : 0 < 2^a := by positivity
    have hn : n = 2*(2^a-1)+1 := by dsimp [n]; rw [pow_succ]; omega
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 2)
    have hm : n%2 = 1 := by omega
    have hd : n/2 = 2^a-1 := by omega
    have hu : k/2 < 2^a := by rw [pow_succ] at hk; omega
    have hlow : (1 : ℕ).choose (k%2) = 1 := by rcases Nat.mod_two_eq_zero_or_one k with h|h <;> simp [h]
    rw [hm,hd,hlow,one_mul] at h
    exact h.trans (ih hu)

/-- Exact 2-adic local minimum. The size condition says that the proposed
endpoint is at least the length of the falling factorial. -/
theorem least_binary_endpoint (k : ℕ) (hk : k < 2^(k.factorial.factorization 2)) :
    IsLeast {n : ℕ | k ≤ n ∧ (n.descFactorial k).factorization 2 ≤ n.centralBinom.factorization 2}
      (2^(k.factorial.factorization 2)-1) := by
  let a := k.factorial.factorization 2
  let m := 2^a-1
  have hkm : k ≤ m := by dsimp [m,a]; omega
  constructor
  · refine ⟨hkm, ?_⟩
    change (m.descFactorial k).factorization 2 ≤ val m
    have hmod : m.choose k ≡ 1 [MOD 2] := mersenne_choose hk
    have hn : ¬ 2 ∣ m.choose k := by
      intro hh
      have hzero := Nat.mod_eq_zero_of_dvd hh
      have : m.choose k % 2 = 1 := hmod
      omega
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul k.factorial_ne_zero (Nat.choose_pos hkm).ne', Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
    exact (val_mersenne a).ge
  · rintro n ⟨hn,hval⟩
    have hf : a ≤ (n.descFactorial k).factorization 2 := by
      apply Nat.factorization_le_factorization_of_dvd_right (Nat.factorial_dvd_descFactorial n k)
        k.factorial_ne_zero
      exact (Nat.descFactorial_pos.mpr hn).ne'
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (hf.trans hval)
    have hu := pow_val_le n
    change 2^a ≤ 2^(val n) at hpow
    change 2^a-1 ≤ n
    omega

end Erdos396Window

#print axioms Erdos396Window.least_binary_endpoint
