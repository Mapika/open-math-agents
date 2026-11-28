import Mathlib

/-!
# A prime-power obstruction for falling factorial windows
Kummer's theorem rules out a large power p^a in any offset with 2i<p.
Both powers of p enter: the first a digit positions cannot carry and at
least a further positions must carry.
-/

namespace Erdos396Window

private theorem term_dvd {n i k : ℕ} (hi : i < k) :
    n-i ∣ n.descFactorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    by_cases he : i = k
    · subst i; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

theorem primePower_barrier {n i k p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hi : i < k) (hip : 2*i < p) (hdiv : p^a ∣ n-i)
    (hw : n.descFactorial k ∣ n.centralBinom) : p^(2*a) ≤ 2*(n-i) := by
  have hn : k ≤ n := by
    by_contra! hlt
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, zero_dvd_iff] at hw
    exact (Nat.centralBinom_pos n).ne' hw
  have hA : a ≤ (n.centralBinom).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mp
      (hdiv.trans ((term_dvd hi).trans hw))
  by_contra! hsmall
  obtain ⟨q,hq⟩ := hdiv
  have hpn : p ≤ p^a := by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ a by omega)
  have he : p^(2*a) = p^a * p^a := by rw [two_mul, pow_add]
  have hq' : 2*q < p^a := by
    rw [hq,he] at hsmall
    nlinarith [Nat.pow_pos hp.pos (n := a)]
  have hdiff : n = p^a * q + i := by omega
  have hsum : n+n < p^(2*a) := by
    rw [he]
    nlinarith [Nat.mul_le_mul_left (p^a) (show 2*q+1 ≤ p^a by omega)]
  have hnpos : n+n ≠ 0 := by omega
  have hlog := (Nat.log_lt_iff_lt_pow hp.one_lt hnpos).mpr hsum
  change a ≤ ((2*n).choose n).factorization p at hA
  rw [two_mul, Nat.factorization_choose' hp hlog] at hA
  have hc : (Finset.Ico 1 (2*a)).filter (fun j => p^j ≤ n%p^j + n%p^j) ⊆
      Finset.Ico (a+1) (2*a) := by
    intro j hj
    obtain ⟨hj', hcarry⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj1,hj2⟩ := Finset.mem_Ico.mp hj'
    refine Finset.mem_Ico.mpr ⟨?_,hj2⟩
    by_contra! hja
    have hjpow : p ≤ p^j := by simpa using Nat.pow_le_pow_right hp.pos hj1
    have hcong : i ≡ n [MOD p^j] :=
      (Nat.modEq_iff_dvd' (by omega)).mpr ((pow_dvd_pow p (by omega : j ≤ a)).trans ⟨q,hq⟩)
    have hmod : n%p^j = i := (show n%p^j = i%p^j from hcong.symm).trans (Nat.mod_eq_of_lt (by omega))
    rw [hmod] at hcarry
    omega
  have hcl := Finset.card_le_card hc
  rw [Nat.card_Ico] at hcl
  omega

end Erdos396Window

#print axioms Erdos396Window.primePower_barrier
