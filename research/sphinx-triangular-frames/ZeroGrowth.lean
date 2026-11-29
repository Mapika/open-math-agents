import ZeroFibonacci

/-!
STATUS: KNOWN. For Craig Knecht's A366704, the signed third-residue formula
already gives this growth ratio in its written Fibonacci corollary.
We derive it from the source counting identity using Mathlib's Binet formula.
-/

namespace SphinxZero
open Real Filter OMA.S_oeis_a366704
open scoped Topology goldenRatio
noncomputable section
private abbrev rate : ℝ := φ^6
private theorem big : 1 < rate := one_lt_pow₀ one_lt_goldenRatio (by decide)

private theorem fib_scale (c j : ℕ) (A : ℝ)
    (ha : Tendsto (fun k : ℕ => (φ^c/rate)^k) atTop (𝓝 A)) :
    Tendsto (fun k : ℕ => (Nat.fib (c*k+j):ℝ)/rate^k) atTop
      (𝓝 (A * φ^j / √5)) := by
  have hψ : |ψ| < 1 := abs_lt.mpr ⟨neg_one_lt_goldenConj, goldenConj_neg.trans zero_lt_one⟩
  have hz : Tendsto (fun k : ℕ => (ψ^c/rate)^k) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    rw [abs_div,abs_pow,abs_of_pos (zero_lt_one.trans big),div_lt_one (zero_lt_one.trans big)]
    exact (pow_le_one₀ (abs_nonneg _) hψ.le).trans_lt big
  have eqn (k : ℕ) : (Nat.fib (c*k+j):ℝ)/rate^k =
      ((φ^c/rate)^k*φ^j - (ψ^c/rate)^k*ψ^j)/√5 := by
    rw [coe_fib_eq]
    simp only [pow_add,pow_mul,div_pow]
    ring
  simp_rw [eqn]
  simpa using ((ha.mul_const (φ^j)).sub (hz.mul_const (ψ^j))).div_const (√5)

private theorem fib_two (j : ℕ) : Tendsto (fun k : ℕ => (Nat.fib (2*k+j):ℝ)/rate^k) atTop (𝓝 0) := by
  have h : |φ^2/rate| < 1 := by
    rw [abs_of_pos (by positivity),div_lt_one (zero_lt_one.trans big)]
    exact pow_lt_pow_right₀ one_lt_goldenRatio (by decide)
  simpa using fib_scale 2 j 0 (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h)

private theorem fib_six (j : ℕ) : Tendsto (fun k : ℕ => (Nat.fib (6*k+j):ℝ)/rate^k) atTop
    (𝓝 (φ^j / √5)) := by
  apply (by simpa using fib_scale 6 j 1 : _)
  simp [div_self (zero_lt_one.trans big).ne']

private def scaled (k : ℕ) : ℝ := 5*(a (3*k):ℝ)/rate^k
private abbrev amplitude : ℝ := 3352*(φ / √5)+786*(1/√5)
private theorem scaled_limit : Tendsto scaled atTop (𝓝 amplitude) := by
  let P (s : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt s big
  have sum := (((((((P 3).const_mul 80).add ((P 2).const_mul 840)).add ((P 1).const_mul 3660)).add
    ((P 0).const_mul 5950)).add ((fib_two 1).const_mul 3468)).sub ((fib_two 0).const_mul 690)).add
    ((fib_six 1).const_mul 3352) |>.add ((fib_six 0).const_mul 786)
  apply Tendsto.congr' _ (by simpa [amplitude] using sum)
  filter_upwards [eventually_ge_atTop 2] with k hk
  have eqn : 5*(a (3*k) : ℝ) =
    80*(k:ℝ)^3 + 840*(k:ℝ)^2 + 3660*(k:ℝ) + 5950
    + 3468*(Nat.fib (2*k+1):ℝ) - 690*(Nat.fib (2*k):ℝ)
    + 3352*(Nat.fib (6*k+1):ℝ) + 786*(Nat.fib (6*k):ℝ) := by exact_mod_cast fibonacci k hk
  simp only [scaled,eqn]
  ring

/-- Exact exponential growth per three extra units of inner side. -/
theorem growth_ratio : Tendsto (fun k : ℕ => (a (3*(k+1)) : ℝ) / a (3*k)) atTop
    (𝓝 (9+4*√5)) := by
  have positive : 0 < amplitude := by positivity
  have lim := ((scaled_limit.comp (tendsto_add_atTop_nat 1)).div scaled_limit positive.ne').const_mul rate
  have exact_rate : rate = 9+4*√5 := by
    calc φ^6 = 8*φ+5 := by linear_combination (φ^4+φ^3+2*φ^2+3*φ+5)*goldenRatio_sq
         _ = 9+4*√5 := by simp only [goldenRatio]; ring
  rw [←exact_rate]
  apply Tendsto.congr' _ (by simpa [positive.ne'] using lim)
  filter_upwards [] with k
  dsimp only [Function.comp_apply,scaled]
  rw [pow_succ]
  field_simp [ne_of_gt (zero_lt_one.trans big)]
end
end SphinxZero
#print axioms SphinxZero.growth_ratio
