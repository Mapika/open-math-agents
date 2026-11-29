import HarmonicBounds

/-! STATUS: PARTIAL. Finite centered logarithmic bounds for comparing harmonic blocks.
The half-integer approximation is classical (DeTemple and Wang, 1991). -/
namespace HarmonicBlocks
open Finset Real

private theorem centered_step (s : ℝ) (hs : 1 ≤ s) :
    let j := s+1
    let d := log (2*j+1) - log (2*s+1) - 1/j
    0 ≤ d ∧ d ≤ 1/s^2 - 1/j^2 := by
  let j := s+1
  let x := 1/(2*j)
  have hj : 1 < j := by dsimp [j]; linarith
  have hjp : 0 < j := by linarith
  have hs' : 0 < s := by linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : x < 1 := by dsimp [x]; apply (div_lt_iff₀ (by positivity)).mpr; linarith
  have hh0 := Real.sum_range_le_log_div hx.le hx1 1
  have hh1 := Real.log_div_le_sum_range_add hx.le hx1 1
  simp only [sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero,
    div_one, Nat.reduceAdd, Nat.reduceMul] at hh0 hh1
  have hex : (1+x)/(1-x) = (2*j+1)/(2*s+1) := by
    apply (div_eq_div_iff (sub_ne_zero.mpr hx1.ne') (by positivity)).mpr
    dsimp [x,j]
    field_simp
    ring
  rw [hex,Real.log_div (by positivity) (by positivity)] at hh0 hh1
  change 0 ≤ log (2*j+1)-log (2*s+1)-1/j ∧ _ ≤ _
  have hxj : 2*x = 1/j := by dsimp [x]; ring
  have hRem : 2*(x^3/(1-x^2)) ≤ 1/s^2-1/j^2 := by
    dsimp [x,j]
    have hD : 0 < 1-(1/(2*(s+1)))^2 := by change 0 < 1-x^2; nlinarith [mul_pos hx (sub_pos.mpr hx1)]
    field_simp
    apply (div_le_iff₀ (by nlinarith [sq_nonneg s] : 0 < 2^2*(s+1)^2-1)).mpr
    nlinarith [sq_nonneg s, pow_nonneg hs'.le 3, pow_nonneg hs'.le 4]
  constructor <;> linarith

theorem centered_block (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) :
    let d := log (2*(v:ℝ)+1)-log (2*(u:ℝ)+1)-mass u v
    0 ≤ d ∧ d ≤ 1/(u:ℝ)^2 - 1/(v:ℝ)^2 := by
  induction v, huv using Nat.le_induction with
  | base => simp [mass]
  | succ v huv ih =>
    have hv : 1 ≤ (v:ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
    have hs := centered_step (v:ℝ) hv
    have hset : Ioc u (v+1) = insert (v+1) (Ioc u v) := by
      ext i
      simp only [mem_Ioc,mem_insert]; omega
    have hh : mass u (v+1) = mass u v + 1/((v:ℝ)+1) := by
      simp [mass,hset,one_div,add_comm]
    dsimp only at ih hs ⊢
    rw [hh,Nat.cast_add_one]
    constructor <;> linarith [hs.1,hs.2,ih.1,ih.2]

end HarmonicBlocks
#print axioms HarmonicBlocks.centered_block
