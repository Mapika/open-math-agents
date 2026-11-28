import Mathlib

/-! STATUS: PARTIAL

Finite-extension power sums for [Michael Ren’s polynomial selection question](https://mathoverflow.net/questions/498708). The exponent N is the geometric sum of r
powers of p. Orthogonality leaves the multiples of N in the binomial
expansion. Lucas's theorem evaluates those coefficients digit by digit.

This formalizes one step of the existence argument in avoidance.tex. It
uses Mathlib's Choose.choose_modEq_choose_mod_mul_choose_div_nat and
FiniteField.sum_pow_units.
-/

open Finset

namespace RenAvoidance

private def repunit (p r : ℕ) : ℕ := ∑ j ∈ range r, p ^ j

private theorem repunit_succ (p r : ℕ) : repunit p (r+1) = p * repunit p r + 1 :=
  geom_sum_succ

private theorem choose_repeated_digits {p : ℕ} [Fact p.Prime] {k a : ℕ} (hk : k < p) (ha : a < p)
    (r : ℕ) : (k * repunit p r).choose (a * repunit p r) ≡ (k.choose a)^r [MOD p] := by
  induction r with
  | zero => simp [repunit,Nat.ModEq.refl]
  | succ r ih =>
    have digit (u : ℕ) (hu : u < p) :
        (u * repunit p (r+1)) % p = u ∧ (u * repunit p (r+1)) / p = u * repunit p r := by
      rw [repunit_succ, show u * (p * repunit p r + 1) = u + p * (u * repunit p r) by ring]
      simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos,
        Nat.mod_eq_of_lt hu, Nat.div_eq_of_lt hu]
    apply Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans
    rw [(digit k hk).1, (digit a ha).1, (digit k hk).2, (digit a ha).2, pow_succ']
    exact ih.mul_left _

private theorem repunit_sign (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (r : ℕ) :
    (-1 : K) ^ repunit p r = (-1) ^ r := by
  induction r with
  | zero => simp [repunit]
  | succ r ih =>
    rw [repunit_succ, pow_succ, pow_mul, neg_one_pow_char K p, ih, pow_succ]

private theorem field_power_sum (K : Type*) [Field K] [Fintype K] (j : ℕ) :
    ∑ x : K, x ^ j = if 0 < j ∧ Fintype.card K - 1 ∣ j then -1 else 0 := by
  classical
  by_cases hj : j = 0
  · subst j
    simp
  rw [if_congr (and_iff_right (Nat.pos_of_ne_zero hj)) rfl rfl,
    ← FiniteField.sum_pow_units K j, Fintype.sum_eq_add_sum_subtype_ne (fun x : K => x^j) 0,
    zero_pow hj, zero_add]
  exact (Fintype.sum_equiv unitsEquivNeZero (fun u : Kˣ => (u : K)^j)
    (fun u : {x : K // x ≠ 0} => (u : K)^j) (fun _ => rfl)).symm

private theorem sum_positive_multiples {R : Type*} [AddCommMonoid R] (f : ℕ → R)
    (k N : ℕ) (hN : 0 < N) :
    (∑ i ∈ range (k*N+1), if 0 < i ∧ N ∣ i then f i else 0) =
      ∑ a ∈ Icc 1 k, f (a*N) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun a _ => a*N)
  · intro a ha
    obtain ⟨al,au⟩ := mem_Icc.mp ha
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_right _ au)),
      Nat.mul_pos al hN, dvd_mul_left _ _⟩
  · intro a ha b hb hab
    exact Nat.eq_of_mul_eq_mul_right hN hab
  · intro i hi
    obtain ⟨hr, pos, ⟨a,hai⟩⟩ := mem_filter.mp hi
    subst i
    have ha : 0 < a := Nat.pos_of_mul_pos_left pos
    refine ⟨a, mem_Icc.mpr ⟨ha, ?_⟩, Nat.mul_comm _ _⟩
    have bound := Nat.le_of_lt_succ (mem_range.mp hr)
    rw [Nat.mul_comm N a] at bound
    exact Nat.le_of_mul_le_mul_right bound hN
  · intro _ _
    rfl

/-- The extension-field moment equals the negative power sum of the signed
binomial coefficients. This includes characteristic two and the empty sum k=0. -/
theorem extension_power_sum (K : Type*) [Field K] [Fintype K] (p r k : ℕ)
    [Fact p.Prime] [CharP K p] (hr : 0 < r) (hk : k < p) (hK : Fintype.card K = p ^ r) :
    (∑ x : K, (x ^ (p-1) - 1) ^ (k * ((p^r-1)/(p-1)))) =
      -∑ a ∈ Icc 1 k, ((-1 : K) ^ (k-a) * (k.choose a : ℕ)) ^ r := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  let N := repunit p r
  have hN : 0 < N := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    simp [N,repunit_succ]
  have hn : (p^r-1)/(p-1) = N := (Nat.geomSum_eq hp r).symm
  have size : Fintype.card K - 1 = (p-1)*N := by
    rw [hK, Nat.mul_comm]
    exact (geom_sum_mul_of_one_le (by omega : 1 ≤ p) r).symm
  rw [hn]
  let f (i : ℕ) : K := (-1 : K) ^ (k*N-i) * ((k*N).choose i : ℕ)
  have orth (i : ℕ) : (∑ x : K, x ^ ((p-1)*i)) = if 0 < i ∧ N ∣ i then -1 else 0 := by
    have hp1 : 0 < p-1 := by omega
    simp only [field_power_sum, size, Nat.mul_dvd_mul_iff_left hp1, Nat.mul_pos_iff_of_pos_left hp1]
  calc
    (∑ x : K, (x ^ (p-1) - 1) ^ (k*N)) =
        ∑ i ∈ range (k*N+1), (∑ x : K, x^((p-1)*i)) * f i := by
      simp_rw [sub_eq_add_neg, add_pow, ← pow_mul, mul_assoc]
      rw [sum_comm]
      simp only [sum_mul, f]
    _ = -(∑ i ∈ range (k*N+1), if 0 < i ∧ N ∣ i then f i else 0) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [orth i]
      split_ifs <;> simp
    _ = -(∑ a ∈ Icc 1 k, f (a*N)) := by rw [sum_positive_multiples f k N hN]
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro a ha
      have hal := (mem_Icc.mp ha).2
      have coeff := (CharP.natCast_eq_natCast K p).mpr (choose_repeated_digits hk (lt_of_le_of_lt hal hk) r)
      rw [Nat.cast_pow] at coeff
      change (-1 : K) ^ (k*N-a*N) * ((k*N).choose (a*N) : ℕ) = _
      rw [← Nat.sub_mul, Nat.mul_comm (k-a) N, pow_mul, repunit_sign K p r, coeff, mul_pow,
        ← pow_mul, ← pow_mul, Nat.mul_comm r (k-a)]

#print axioms extension_power_sum

end RenAvoidance
