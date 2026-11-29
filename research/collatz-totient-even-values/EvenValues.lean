import OMAStatements.S_oeis_a319385

/-!
# Integral totient sums on Collatz trajectories

We give two infinite progressions of even values in Michel Lagneau's A319385.
The odd-value assertion also has an independent proof in registry PR #85198. The powers of two already
visible in the source give all the odd values. More generally, multiplying
any odd starting value by a power of two adds a linear term to the sum up
to the first visit to one. Applying the formula to the odd parts 13 and 53
observed by Lagneau gives the even progressions 34+26j and 36+106j.

Source: https://oeis.org/A319385. Registered statement by Sudharsan Rajendiran.
-/

namespace CollatzTotient
open OMA.S_oeis_a319385

def FirstSum (m t : ℕ) (v : ℚ) : Prop :=
  1 ≤ m ∧ f^[t] m = 1 ∧ (∀ i < t, f^[i] m ≠ 1) ∧ trajSum m t = v

private theorem prepend {m t : ℕ} {v : ℚ} (h : FirstSum m t v) :
    FirstSum (2*m) (t+1) (v + (2*m:ℕ)/(Nat.totient (2*m):ℚ)) := by
  obtain ⟨hm,hit,first,sum⟩ := h
  have step : f (2*m) = m := by simp [f]
  refine ⟨by omega,by rwa [Function.iterate_succ_apply,step],?_,?_⟩
  · intro i hi
    cases i with
    | zero => simp
    | succ i =>
      rw [Function.iterate_succ_apply,step]
      exact first i (by omega)
  · unfold trajSum at sum ⊢
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply,step,Function.iterate_zero_apply,sum]

/-- Exact change in both first hitting time and sum along a ray with fixed odd part. -/
theorem ray {q t : ℕ} {v : ℚ} (odd : Odd q) (hit : FirstSum q t v) (r : ℕ) :
    FirstSum (2^r*q) (t+r) (v+(r:ℚ)*(2*q:ℚ)/(q.totient:ℚ)) := by
  induction r with
  | zero => simpa using hit
  | succ r ih =>
    have step := prepend ih
    have eqn : 2 * (2^r*q) = 2^(r+1)*q := by ring
    rw [eqn, Nat.totient_mul ((Nat.coprime_two_left.mpr odd).pow_left _),
      Nat.totient_prime_pow_succ Nat.prime_two] at step
    convert step using 1
    · omega
    · have hq : (q.totient:ℚ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hit.1).ne'
      push_cast
      norm_num
      rw [pow_succ]
      field_simp
      ring

private theorem one : FirstSum 1 0 1 := by
  simp [FirstSum,trajSum]

/-- Every odd target is reached along an explicit power-of-two trajectory. -/
theorem all_odd : type_of% @OMA.S_oeis_a319385.main := by
  rintro k ⟨r,rfl⟩
  refine ⟨2^r,r,?_⟩
  have h := ray (q:=1) (by decide) one r
  simpa [FirstSum, Nat.cast_add, Nat.cast_mul, add_comm, mul_comm] using h

private theorem thirteen : FirstSum 13 9 (113/6) := by
  refine ⟨by decide,by decide,by decide,?_⟩
  unfold trajSum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd]
  decide +kernel
private theorem fiftythree : FirstSum 53 11 (309/13) := by
  refine ⟨by decide,by decide,by decide,?_⟩
  unfold trajSum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd]
  decide +kernel

theorem even_progressions (j : ℕ) :
    FirstSum (2^(7+12*j)*13) (9+(7+12*j)) (34+26*j) ∧
    FirstSum (2^(6+52*j)*53) (11+(6+52*j)) (36+106*j) := by
  constructor
  · have h := ray (by decide) thirteen (7+12*j)
    convert h using 1
    norm_num [show Nat.totient 13 = 12 by decide]
    all_goals ring
  · have h := ray (by decide) fiftythree (6+52*j)
    convert h using 1
    norm_num [show Nat.totient 53 = 52 by decide]
    all_goals ring

end CollatzTotient
