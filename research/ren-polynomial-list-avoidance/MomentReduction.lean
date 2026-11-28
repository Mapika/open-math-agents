import OMAStatements.S_mo_498708

/-!
# Polynomial avoidance over a prime field

Credit: @Mapika. Source: Michael Ren, https://mathoverflow.net/questions/498708.
Ren proposed applying the combinatorial Nullstellensatz to an indicator of vanishing moments.
H1 asks for one explicit coefficient: its exponent is zero at 0 and p - d - 1 at all other
points. H2 asks which forbidden sets obstruct smaller degrees. The proof evaluates the indicator,
then constructs the interpolant from the point indicators 1 - (X - t)^(p-1). Vanishing moments
cancel its coefficients above d. A separate mathematical argument for H1 uses finite-field
power sums; no such argument is assumed in the proof of this implication.
-/

open Polynomial
open scoped BigOperators Polynomial

namespace OMA.R_mo_498708_R1

variable {p : ℕ} [Fact p.Prime]

private lemma interpolate_eval (y : ZMod p → ZMod p) (x : ZMod p) :
    (∑ t : ZMod p, C (y t) * (1 - (X + C (-t)) ^ (p - 1))).eval x = y x := by
  classical
  have hp : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  simp only [eval_finsetSum, eval_mul, eval_C, eval_sub, eval_one,
    eval_pow, eval_add, eval_X]
  rw [Finset.sum_eq_single x]
  · simp [zero_pow hp.ne']
  · intro t _ htx
    have hn : x + -t ≠ 0 := by simpa [← sub_eq_add_neg] using sub_ne_zero.mpr htx.symm
    simp [ZMod.pow_card_sub_one_eq_one hn]
  · simp

private lemma interpolate_natDegree_le {d : ℕ} (y : ZMod p → ZMod p)
    (h : ∀ j < p - 1 - d, ∑ t : ZMod p, t ^ j * y t = 0) :
    (∑ t : ZMod p, C (y t) * (1 - (X + C (-t)) ^ (p - 1))).natDegree ≤ d := by
  classical
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have hzero : (1 : (ZMod p)[X]).coeff i = 0 := by simp [coeff_one, show i ≠ 0 by omega]
  simp only [finsetSum_coeff, coeff_C_mul, coeff_sub, hzero, zero_sub,
    coeff_X_add_C_pow]
  by_cases he : i ≤ p - 1
  · have hz := h (p - 1 - i) (by omega)
    calc
      _ = ∑ t : ZMod p, ((-( (-1 : ZMod p) ^ (p - 1 - i))) *
          ((p - 1).choose i : ZMod p)) * (t ^ (p - 1 - i) * y t) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [← neg_one_mul t, mul_pow]
            ring
      _ = 0 := by rw [← Finset.mul_sum, hz, mul_zero]
  · simp [Nat.choose_eq_zero_of_lt (by omega : p - 1 < i)]

theorem polynomial_of_moments {d : ℕ} (y : ZMod p → ZMod p)
    (h : ∀ j < p - 1 - d, ∑ t : ZMod p, t ^ j * y t = 0) :
    ∃ f : (ZMod p)[X], f.natDegree ≤ d ∧ ∀ x, f.eval x = y x :=
  ⟨_, interpolate_natDegree_le y h, interpolate_eval y⟩

private lemma degree_exponent (k : ℕ) : (Finsupp.equivFunOnFinite.symm (fun x : ZMod p => if x = 0 then 0 else k)).degree = (p-1)*k := by
  classical
  rw [Finsupp.degree_eq_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, if_pos, add_zero]
  calc
    _ = ∑ _t ∈ (Finset.univ.erase (0 : ZMod p)), k := by
      apply Finset.sum_congr rfl
      intro t ht
      simp [(Finset.mem_erase.mp ht).1]
    _ = _ := by simp [Finset.card_erase_of_mem]

private lemma degree_indicator (k : ℕ) : (∏ j ∈ Finset.range k, (1 - (∑ t : ZMod p, MvPolynomial.C (t ^ j) * MvPolynomial.X t : MvPolynomial (ZMod p) (ZMod p)) ^ (p - 1))).totalDegree ≤ (p-1)*k := by
  classical
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _j ∈ Finset.range k, (p - 1) := by
      apply Finset.sum_le_sum
      intro j _
      apply (MvPolynomial.totalDegree_sub _ _).trans
      apply max_le
      · simp
      · apply (MvPolynomial.totalDegree_pow _ _).trans
        suffices (∑ t : ZMod p, MvPolynomial.C (t ^ j) * MvPolynomial.X t : MvPolynomial (ZMod p) (ZMod p)).totalDegree ≤ 1 by nlinarith
        apply MvPolynomial.totalDegree_finsetSum_le
        intro t _
        exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, Nat.zero_add])
    _ = _ := by simp [Nat.mul_comm]

/-- Nonvanishing of a single explicit coefficient in Ren's moment polynomial. -/
def H1 : Prop := ∀ (p k : ℕ) [Fact p.Prime], k < p →
  let L (j : ℕ) := ∑ t : ZMod p,
    (MvPolynomial.C (t ^ j) * MvPolynomial.X t : MvPolynomial (ZMod p) (ZMod p))
  let P := ∏ j ∈ Finset.range k, (1 - L j ^ (p - 1))
  let E := Finsupp.equivFunOnFinite.symm (fun x : ZMod p => ite (x = 0) 0 k)
  P.coeff E ≠ 0

/-- Degree optimality: every smaller degree admits a blocking family. -/
def H2 : Prop := ∀ (p d e : ℕ) [Fact p.Prime], d < p → e < d →
  ∃ A : ZMod p → Finset (ZMod p), (∀ x, (A x).card = d) ∧
  ∀ f : (ZMod p)[X], f.natDegree ≤ e → ∃ x, f.eval x ∈ A x

theorem main : H1 → H2 → type_of% @OMA.S_mo_498708.main := by
  classical
  intro c lower p d hp hd
  constructor
  · intro A hA
    let k := p - 1 - d
    let L (j : ℕ) := ∑ t : ZMod p,
      (MvPolynomial.C (t ^ j) * MvPolynomial.X t : MvPolynomial (ZMod p) (ZMod p))
    let P := ∏ j ∈ Finset.range k, (1 - L j ^ (p - 1))
    let E := Finsupp.equivFunOnFinite.symm (fun x : ZMod p => if x = 0 then 0 else k)
    have hne : P.coeff E ≠ 0 := c p k (by dsimp [k]; omega)
    have hdge : E.degree ≤ P.totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    have hdeq : P.totalDegree = E.degree := by
      apply le_antisymm _ hdge
      change _ ≤ (Finsupp.equivFunOnFinite.symm (fun x : ZMod p => if x = 0 then 0 else k)).degree
      rw [degree_exponent]
      exact degree_indicator _
    obtain ⟨y, hy, he⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero
      P E hne hdeq (fun x => (A x)ᶜ) (by
        intro x
        simp only [E, Finsupp.equivFunOnFinite_symm_apply_apply,
          Finset.card_compl, ZMod.card, hA]
        split <;> omega)
    obtain ⟨f, hf, hfval⟩ := polynomial_of_moments (d := d) y (by
      intro j hj
      by_contra hh
      have hh' : MvPolynomial.eval y (L j) ≠ 0 := by simpa [L] using hh
      apply he
      simp only [P, map_prod, map_sub, map_one, map_pow]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hj)
        (by
          have hv := ZMod.pow_card_sub_one_eq_one hh'
          rw [hv, sub_self]))
    exact ⟨f, hf, fun x => hfval x ▸ (Finset.mem_compl.mp (hy x))⟩
  · intro e he
    by_contra! h
    obtain ⟨A, ha, hc⟩ := lower p d e hd h
    obtain ⟨f, hf, hval⟩ := he A ha
    obtain ⟨x, hx⟩ := hc f hf
    exact hval x hx

end OMA.R_mo_498708_R1
