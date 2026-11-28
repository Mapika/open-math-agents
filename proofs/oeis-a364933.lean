import OMAStatements.S_oeis_a364933
import Mathlib

open OMA.S_oeis_a364933

namespace OMA.A364933Proof

theorem A023900_one : A023900 1 = 1 := by simp [A023900]

theorem A023900_prime (p : ℕ) (hp : p.Prime) : A023900 p = 1 - (p : ℤ) := by
  simp [A023900, hp.primeFactors]

/-- For `g ≥ 2`, `A023900 g ≠ 1`: an odd prime factor makes it even, otherwise it is `-1`. -/
theorem A023900_ne_one (g : ℕ) (hg : 2 ≤ g) : A023900 g ≠ 1 := by
  by_cases h : ∃ q ∈ g.primeFactors, q ≠ 2
  · obtain ⟨q, hq, hq2⟩ := h
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hodd : q % 2 = 1 := by
      rcases hqp.eq_two_or_odd with h2 | h2
      · exact absurd h2 hq2
      · exact h2
    have h1 : (1 - (q : ℤ)) ∣ A023900 g := Finset.dvd_prod_of_mem _ hq
    have h2 : (2 : ℤ) ∣ 1 - (q : ℤ) := by
      refine ⟨-((q : ℤ) / 2), ?_⟩
      omega
    intro hc
    rw [hc] at h1
    have := dvd_trans h2 h1
    omega
  · push_neg at h
    have hne : g.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have hs : g.primeFactors = {2} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      obtain ⟨q, hq⟩ := hne
      refine ⟨?_, h⟩
      rw [← h q hq]
      exact hq
    simp [A023900, hs]

/-- For composite `k`, `|A023900 k| < k - 1`. -/
theorem A023900_abs_lt (k : ℕ) (hk : 2 ≤ k) (hnp : ¬ k.Prime) :
    |A023900 k| < (k : ℤ) - 1 := by
  have e1 : |A023900 k| = ((∏ p ∈ k.primeFactors, (p - 1) : ℕ) : ℤ) := by
    rw [A023900, Finset.abs_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [abs_sub_comm, abs_of_nonneg (by omega), Nat.cast_sub hp1]
    simp
  have hkey := Nat.totient_mul_prod_primeFactors k
  have hrad : ∏ p ∈ k.primeFactors, p ≤ k :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd k)
  have hle : ∏ p ∈ k.primeFactors, (p - 1) ≤ Nat.totient k := by
    have h2 : k * ∏ p ∈ k.primeFactors, (p - 1) ≤ k * Nat.totient k := by
      rw [← hkey, mul_comm (Nat.totient k)]
      exact Nat.mul_le_mul_right _ hrad
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hlt := Nat.totient_lt k (by omega)
  have hne : Nat.totient k ≠ k - 1 := fun h => hnp ((Nat.totient_eq_iff_prime (by omega)).mp h)
  rw [e1]
  have : ∏ p ∈ k.primeFactors, (p - 1) < k - 1 := by omega
  omega

/-- The summand of `a n`, split into the coprime part and the prime-divisor part. -/
theorem term_eq (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (if A191904 n k = A191898 n k then A191898 n k else 0) =
      (if k ≠ 1 ∧ Nat.Coprime n k then (1 : ℤ) else 0) +
        (if k.Prime ∧ k ∣ n then 1 - (k : ℤ) else 0) := by
  rcases (show k = 1 ∨ 2 ≤ k by omega) with h1 | h2
  · subst h1
    have hnp : ¬ (1 : ℕ).Prime := Nat.not_prime_one
    simp [A191904, A191898, A023900_one, hnp]
  · by_cases hc : Nat.Coprime n k
    · have hnd : ¬ k ∣ n := by
        intro hd
        have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hc) hd
        omega
      have hg : Nat.gcd n k = 1 := hc
      simp [A191904, A191898, hg, A023900_one, hnd, show k ≠ 1 by omega]
    · by_cases hpd : k.Prime ∧ k ∣ n
      · have hg : Nat.gcd n k = k := Nat.gcd_eq_right hpd.2
        simp [A191904, A191898, hg, A023900_prime k hpd.1, hpd.2, hpd.1, hc]
      · rw [if_neg (show ¬(k ≠ 1 ∧ n.Coprime k) by tauto), if_neg hpd, if_neg]
        · simp
        · intro heq
          by_cases hd : k ∣ n
          · have hg : Nat.gcd n k = k := Nat.gcd_eq_right hd
            have hnp : ¬ k.Prime := fun hp => hpd ⟨hp, hd⟩
            have hb := A023900_abs_lt k h2 hnp
            simp only [A191904, A191898, if_pos hd, hg] at heq
            rw [← heq] at hb
            rw [abs_sub_comm, abs_of_nonneg (by omega)] at hb
            omega
          · have hg2 : 2 ≤ Nat.gcd n k := by
              have hpos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left _ (by omega)
              have : Nat.gcd n k ≠ 1 := hc
              omega
            simp only [A191904, A191898, if_neg hd] at heq
            exact A023900_ne_one _ hg2 heq.symm

theorem sum_coprime (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (if k ≠ 1 ∧ Nat.Coprime n k then (1 : ℤ) else 0) =
      (Nat.totient n : ℤ) - 1 := by
  rw [Finset.sum_boole]
  have hset : {k ∈ Finset.Icc 1 n | k ≠ 1 ∧ Nat.Coprime n k} =
      ({x ∈ Finset.Ico 1 (1 + n) | n.Coprime x}).erase 1 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase, Finset.mem_Ico]
    omega
  have hmem : 1 ∈ {x ∈ Finset.Ico 1 (1 + n) | n.Coprime x} := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨by omega, Nat.coprime_one_right n⟩
  rw [hset, Finset.card_erase_of_mem hmem, Nat.filter_coprime_Ico_eq_totient]
  have : 1 ≤ Nat.totient n := Nat.totient_pos.mpr (by omega)
  push_cast [this]
  ring

theorem sum_prime (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (if k.Prime ∧ k ∣ n then 1 - (k : ℤ) else 0) =
      (n.primeFactors.card : ℤ) - ∑ p ∈ n.primeFactors, (p : ℤ) := by
  rw [← Finset.sum_filter]
  have hset : {k ∈ Finset.Icc 1 n | k.Prime ∧ k ∣ n} = n.primeFactors := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨_, hp, hd⟩
      exact ⟨hp, hd, by omega⟩
    · rintro ⟨hp, hd, _⟩
      exact ⟨⟨hp.one_lt.le, Nat.le_of_dvd (by omega) hd⟩, hp, hd⟩
  rw [hset, Finset.sum_sub_distrib]
  simp

end OMA.A364933Proof

open OMA.A364933Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a364933.main := by
  intro n hn
  unfold a A057859 A008472
  rw [Finset.sum_congr rfl fun k hk => term_eq n k hn (Finset.mem_Icc.mp hk).1
    (Finset.mem_Icc.mp hk).2, Finset.sum_add_distrib, sum_coprime n hn, sum_prime n hn]
  ring
