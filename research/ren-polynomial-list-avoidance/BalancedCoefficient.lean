import Mathlib

/-! STATUS: PARTIAL

The balanced monomial coefficient in Ren's proof of polynomial avoidance, extracted by
summing over a finite field. This is the endpoint calculation complementary to Mathlib's
strict degree bound in `MvPolynomial.sum_eval_eq_zero`. See Michael Ren, MO 498708,
https://mathoverflow.net/questions/498708, and the accompanying existence manuscript.
-/

namespace RenAvoidance

open MvPolynomial Finset

private theorem sum_fermat_powers (K : Type*) [Fintype K] [Field K] :
    ∑ x : K, x ^ (Fintype.card K - 1) = -1 := by
  classical
  have hq : 0 < Fintype.card K - 1 := by have := Fintype.one_lt_card (α := K); omega
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun x : K => x ^ (Fintype.card K - 1)) 0,
    zero_pow hq.ne', zero_add]
  calc
    _ = ∑ _ : {x : K // x ≠ 0}, (1 : K) := by
      apply Fintype.sum_congr
      intro x
      exact FiniteField.pow_card_sub_one_eq_one _ x.2
    _ = -1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_one]
      rw [← Fintype.card_congr (unitsEquivNeZero (G₀ := K))]
      simp [Fintype.card_units, Nat.cast_sub (show 1 ≤ Fintype.card K by omega)]

/-- At the Chevalley–Warning degree threshold, the sum of the values of a polynomial
is precisely its balanced coefficient, up to the sign from the number of variables. -/
theorem sum_eval_eq_signed_coeff {K ι : Type*} [Field K] [Fintype K] [Fintype ι] [DecidableEq ι]
    (f : MvPolynomial ι K) (hdeg : f.totalDegree ≤ (Fintype.card K - 1) * Fintype.card ι) :
    ∑ x : ι → K, eval x f =
      (-1 : K) ^ Fintype.card ι *
        f.coeff (Finsupp.equivFunOnFinite.symm (fun _ : ι => Fintype.card K - 1)) := by
  classical
  let q := Fintype.card K - 1
  let e : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : ι => q)
  have he (i : ι) : e i = q := rfl
  calc
    _ = ∑ m ∈ f.support, f.coeff m * ∏ i, ∑ z : K, z ^ m i := by
      simp only [eval_eq']
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Fintype.prod_sum, Finset.mul_sum]
    _ = f.coeff e * ∏ i, ∑ z : K, z ^ e i := by
      apply Finset.sum_eq_single e
      · intro m hm hne
        have hsmall : ∃ i, m i < q := by
          by_contra! hall
          have hlt : ∃ i, q < m i := by
            by_contra! hsame
            exact hne (Finsupp.ext fun i => (Nat.le_antisymm (hsame i) (hall i)).trans (he i).symm)
          obtain ⟨i, hi⟩ := hlt
          have hsum := Finset.sum_lt_sum (s := (Finset.univ : Finset ι))
            (f := fun _ => q) (g := fun i => m i) (fun x _ => hall x) ⟨i, by simp, hi⟩
          have hle : m.degree ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
          rw [Finsupp.degree_eq_sum] at hle
          simp [q] at hsum
          exact (Nat.not_lt_of_ge (hle.trans hdeg)) (by simpa only [Nat.mul_comm] using hsum)
        obtain ⟨i, hi⟩ := hsmall
        rw [Finset.prod_eq_zero (i := i) (by simp) (FiniteField.sum_pow_lt_card_sub_one K _ hi), mul_zero]
      · intro hn
        simp [MvPolynomial.notMem_support_iff.mp hn]
    _ = _ := by simp [he, q, sum_fermat_powers, e, mul_comm]

#print axioms sum_eval_eq_signed_coeff
end RenAvoidance
