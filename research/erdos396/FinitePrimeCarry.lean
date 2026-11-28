import Mathlib

/-!
# Finite-prime progressions for descending factorial windows

For the length-h window n(n-1)...(n-h+1), taking n = -1 modulo suitable
prime powers makes every prescribed prime's window valuation exactly its
valuation in h!. Kummer's carry formula gives as much extra valuation in
the central binomial coefficient as requested.

Background: C. Pomerance, Divisors of the Middle Binomial Coefficient
(American Mathematical Monthly, 2015), and Erdős problem 396.
-/

namespace FinitePrimeCarry

/-- A run of b trailing digits p-1 forces b carries when n is doubled. -/
theorem trailing_carries {p n b : ℕ} (hp : p.Prime) (hd : p ^ b ∣ n + 1) :
    b ≤ n.centralBinom.factorization p := by
  let u := max (b + 1) (Nat.log p (n + n) + 1)
  have hu : Nat.log p (n + n) < u :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hu]
  calc
    b = (Finset.Ico 1 (b+1)).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hi1,hib⟩ := Finset.mem_Ico.mp hi
      have hib' : i ≤ b := by omega
      have hiu := hib.trans_le (le_max_left (b+1) (Nat.log p (n+n)+1))
      have hd' : p^i ∣ n+1 := (pow_dvd_pow p hib').trans hd
      have hpi : 1 < p^i := one_lt_pow₀ hp.one_lt (by omega)
      have hmod := Nat.mod_lt n (by omega : 0 < p^i)
      have he := Nat.mod_eq_zero_of_dvd hd'
      rw [Nat.add_mod] at he
      rw [Nat.mod_eq_of_lt hpi] at he
      have hm : n % p ^ i + 1 = p ^ i := by
        by_contra! hn
        have hlt : n % p ^ i + 1 < p ^ i := by omega
        rw [Nat.mod_eq_of_lt hlt] at he
        exact Nat.succ_ne_zero _ he
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi1,hiu⟩, by omega⟩

/-- Complementary nonzero summands of a multiple of p^b have equal valuation
whenever one of them is less than p^b. -/
theorem complementary_valuation {p b x y : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hy : 0 < y) (hyb : y < p^b) (hd : p^b ∣ x+y) :
    x.factorization p = y.factorization p := by
  have hynd : ¬ p^b ∣ y := fun h => (not_le_of_gt hyb) (Nat.le_of_dvd hy h)
  have hxnd : ¬ p^b ∣ x := fun h => hynd ((Nat.dvd_add_right h).mp hd)
  have hxlt : x.factorization p < b := by
    by_contra! h
    exact hxnd ((hp.pow_dvd_iff_le_factorization hx.ne').mpr h)
  have hylt : y.factorization p < b := by
    by_contra! h
    exact hynd ((hp.pow_dvd_iff_le_factorization hy.ne').mpr h)
  apply le_antisymm
  · apply (hp.pow_dvd_iff_le_factorization hy.ne').mp
    exact (Nat.dvd_add_right (Nat.ordProj_dvd x p)).mp ((pow_dvd_pow p hxlt.le).trans hd)
  · apply (hp.pow_dvd_iff_le_factorization hx.ne').mp
    exact (Nat.dvd_add_left (Nat.ordProj_dvd y p)).mp ((pow_dvd_pow p hylt.le).trans hd)

/-- The window has the same local valuation as h factorial. -/
theorem window_valuation {p n b h : ℕ} (hp : p.Prime) (hn : h ≤ n)
    (hsmall : h < p^b) (hd : p^b ∣ n + 1) :
    (n.descFactorial h).factorization p = h.factorial.factorization p := by
  induction h with
  | zero => simp
  | succ h ih =>
    have he := complementary_valuation (x := n-h) (y := h+1) hp (by omega) (by omega) hsmall
      (by simpa only [show n-h+(h+1) = n+1 by omega] using hd)
    rw [Nat.descFactorial_succ, Nat.factorial_succ, Nat.factorization_mul (by omega)
      (Nat.descFactorial_pos.mpr (by omega)).ne', Nat.factorization_mul (by omega)
      (Nat.factorial_ne_zero _), Finsupp.add_apply, Finsupp.add_apply, he, ih (by omega) (by omega)]

/-- Precision required for prime p, window length h, and extra valuation a. -/
def precision (p h a : ℕ) : ℕ :=
  max (Nat.log p h + 1) (h.factorial.factorization p + a)

/-- A single modulus for all the prescribed primes; the empty product is one. -/
def modulus (S : Finset ℕ) (h a : ℕ) : ℕ := ∏ p ∈ S, p ^ precision p h a

theorem modulus_pos {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (h a : ℕ) :
    0 < modulus S h a :=
  Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _

theorem residue_class {S : Finset ℕ} {n h a : ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hn : h ≤ n) (hclass : modulus S h a ∣ n+1) :
    ∀ p ∈ S, (n.descFactorial h).factorization p = h.factorial.factorization p ∧
      (n.descFactorial h).factorization p + a ≤ n.centralBinom.factorization p := by
  intro p hp
  have hpp := hS p hp
  have hdiv : p ^ precision p h a ∣ n+1 :=
    (Finset.dvd_prod_of_mem (fun q => q ^ precision q h a) hp).trans hclass
  have hlt : h < p ^ precision p h a :=
    (Nat.lt_pow_succ_log_self hpp.one_lt h).trans_le
      (Nat.pow_le_pow_right hpp.pos (le_max_left _ _))
  have he := window_valuation hpp hn hlt hdiv
  exact ⟨he, he ▸ (le_max_right _ _).trans (trailing_carries hpp hdiv)⟩

/-- Every term of this explicit arithmetic progression passes every selected
prime, with a surplus of at least a in the central binomial valuation. -/
theorem progression (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (k a t : ℕ) :
    let n := (t+k+2) * modulus S (k+1) a - 1
    ∀ p ∈ S, (n.descFactorial (k+1)).factorization p = (k+1).factorial.factorization p ∧
      (n.descFactorial (k+1)).factorization p + a ≤ n.centralBinom.factorization p := by
  dsimp only
  have hm := modulus_pos hS (k+1) a
  have hle : t+k+2 ≤ (t+k+2) * modulus S (k+1) a := Nat.le_mul_of_pos_right _ hm
  apply residue_class hS (by omega)
  rw [Nat.sub_add_cancel (by omega)]
  exact dvd_mul_left _ _

#print axioms trailing_carries
#print axioms progression

end FinitePrimeCarry
