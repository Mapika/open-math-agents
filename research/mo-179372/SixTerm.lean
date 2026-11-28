import Solution

namespace OMA.S_mo_179372

/-- Integer potential on ten consecutive membership indicators. Shortest-path
relaxation with edge costs five times the emitted bit minus one gives its
negative. The next lemma checks the certificate without trusting the search. -/
private def sixPotential (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : ℕ :=
  if b0 then
    if b1 || b2 || b3 || b4 then 0
    else if b5 then (if b6 || b7 || b8 || b9 then 0 else 1)
    else if b6 then (if b7 || b8 || b9 then 1 else 2) else 0
  else if b1 then
    if b2 || b3 || b4 || b5 then 1
    else if b6 then (if b7 || b8 || b9 then 1 else 2)
    else if b7 then 2 else 1
  else if b2 then
    if b3 || b4 || b5 || b6 then 2
    else if b7 then (if b8 || b9 then 2 else 3)
    else if b8 then 3 else 2
  else if b3 then
    if b4 || b5 || b6 || b7 then 3
    else if b8 == b9 then 3 else 4
  else if b4 then (if b5 || b6 || b7 || b8 then 4 else 5)
  else if b5 then (if b6 || b7 || b8 || b9 then 5 else 6)
  else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4000 in
private theorem sixPotential_step :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool,
      (b0 ∨ b1 ∨ b2 ∨ b3 ∨ b4 ∨ b5) →
      (b0 ∨ b2 ∨ b4 ∨ b6 ∨ b8 ∨ b10) →
      sixPotential b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 + 1 ≤
      sixPotential b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 + 5 * (if b0 then 1 else 0) := by
  decide +kernel

/-- Just the length-six progressions of steps one and two force this bound. -/
theorem six_density_lower {D : Finset ℕ} (h1 : 1 ∈ D) (h2 : 2 ∈ D)
    {H : Set ℕ} {x : ℝ} (hh : Hits 6 D H) (hx : HasDensity H x) :
    1 / 5 ≤ x := by
  let b := hitBit H
  let P (n : ℕ) := sixPotential (b n) (b (n+1)) (b (n+2)) (b (n+3))
    (b (n+4)) (b (n+5)) (b (n+6)) (b (n+7)) (b (n+8)) (b (n+9))
  have step (n : ℕ) : P (n+1) + 1 ≤ P n + 5 * (if b n then 1 else 0) := by
    have hw (d : ℕ) (hd : d ∈ D) : ∃ j < 6, b (n + j*d) = true := by
      obtain ⟨j,hj,hmem⟩ := hh (n+1) (by omega) d hd
      exact ⟨j,hj,hitBit_eq_true.mpr (by simpa only [Nat.add_right_comm] using hmem)⟩
    apply sixPotential_step
    · obtain ⟨j, hj, h⟩ := hw 1 h1
      interval_cases j <;> simp_all
    · obtain ⟨j, hj, h⟩ := hw 2 h2
      interval_cases j <;> simp_all
  have accumulate (n : ℕ) : (P n : ℝ) + n ≤ P 0 +
      5 * ∑ i ∈ Finset.range n, (if b i then (1 : ℝ) else 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := step n
      have hs' : (P (n+1) : ℝ) + 1 ≤ P n + 5 * (if b n then (1 : ℝ) else 0) := by
        by_cases hb : b n = true <;> simp only [hb, if_true] at hs ⊢ <;> exact_mod_cast hs
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith
  apply bound_density H x (1/5) ((P 0 : ℝ)/5) hx
  intro n
  change 1/5 * (n : ℝ) ≤ (∑ i ∈ Finset.range n, if b i then (1 : ℝ) else 0) + P 0 / 5
  have hp : (0 : ℝ) ≤ P n := by exact_mod_cast Nat.zero_le (P n)
  linarith [accumulate n]

/-- In Zheng's six-term example, multiples of five meet all the prescribed
progressions and attain the least possible natural density. -/
theorem six_three_steps_exact :
    Hits 6 {1, 2, 3} (periodicSet 5 {0}) ∧
    HasDensity (periodicSet 5 {0}) (1/5) ∧
    ∀ (H : Set ℕ) (x : ℝ), Hits 6 {1, 2, 3} H → HasDensity H x → 1/5 ≤ x := by
  refine ⟨?_, ?_, fun _ _ => six_density_lower (by decide) (by decide)⟩
  · intro a _ d hd
    have hsmall : 0 < d ∧ d < 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      omega
    have residues : ∀ (r : Fin 5) (e : Fin 4), 0 < e.val →
        ∃ j : Fin 6, (r.val + j.val * e.val) % 5 = 0 := by decide
    obtain ⟨j,hj⟩ := residues ⟨a%5, Nat.mod_lt _ (by decide)⟩ ⟨d,hsmall.2⟩ hsmall.1
    refine ⟨j,j.isLt,?_⟩
    change (a + j.val*d)%5 ∈ ({0} : Finset ℕ)
    exact Finset.mem_singleton.mpr ((Nat.mod_add_mod a 5 (j.val*d)).symm.trans hj)
  · simpa using periodic_hasDensity (p := 5) (R := {0}) (by decide) (by decide)

end OMA.S_mo_179372
