import Mathlib

namespace HarmonicBlocks

open Filter Finset Real

/-- A strict harmonic block, in absolute (already shifted) endpoint coordinates. -/
noncomputable def mass (u v : ℕ) : ℝ := ∑ j ∈ Ioc u v, (j : ℝ)⁻¹

private theorem integral_eq_log (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) :
    (∫ x : ℝ in (u : ℝ)..v, x⁻¹) = log ((v : ℝ) / u) := by
  apply integral_inv
  rw [Set.uIcc_of_le (by exact_mod_cast huv)]
  simp only [Set.mem_Icc, not_and]
  intro h
  have : (0 : ℝ) < u := by exact_mod_cast hu
  linarith

theorem log_bounds (u v : ℕ) (hu : 0 < u) (h : u ≤ v) :
    log (((v : ℝ)+1)/(u+1)) ≤ mass u v ∧ mass u v ≤ log ((v : ℝ)/u) := by
  have huu : 0 < (u:ℝ) := by exact_mod_cast hu
  have hss := Nat.succ_le_succ h
  have lower := (inv_antitoneOn_Icc_right (show (0:ℝ) < ↑(u+1) by positivity)).integral_le_sum_Ico hss
  have upper := (inv_antitoneOn_Icc_right huu).sum_le_integral_Ico h
  rw [integral_eq_log (u+1) (v+1) (by omega) hss] at lower
  rw [integral_eq_log u v hu h] at upper
  constructor
  · simpa [mass, Ico_add_one_add_one_eq_Ioc, Nat.succ_eq_add_one] using lower
  · unfold mass
    rw [← Ico_add_one_add_one_eq_Ioc, ← sum_Ico_add' (fun j : ℕ => (j : ℝ)⁻¹) u v 1]
    exact upper

/-- The least endpoint exceeding any prescribed earlier mass always exists. -/
theorem exists_larger (u : ℕ) (hu : 0 < u) (b : ℝ) : ∃ v, u ≤ v ∧ b < mass u v := by
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp b * ((u:ℝ)+1))
  let v := max u m
  have huv : u ≤ v := le_max_left _ _
  have hv : (m:ℝ) ≤ v := by exact_mod_cast (le_max_right u m)
  have hpos : (0:ℝ) < u+1 := by positivity
  have hb : Real.exp b < ((v:ℝ)+1)/(u+1) := (lt_div_iff₀ hpos).mpr (by linarith)
  exact ⟨v, huv, (Real.lt_log_iff_exp_lt (by positivity)).mpr hb |>.trans_le (log_bounds u v hu huv).1⟩

/-- Exact one-step overshoot for the least strict endpoint, uniformly in the threshold. -/
theorem overshoot (u : ℕ) (hu : 0 < u) (b : ℝ) (hb : 0 ≤ b) :
    let w := sInf {j : ℕ | b < mass u j}
    u < w ∧ b < mass u w ∧ mass u w ≤ b + (w : ℝ)⁻¹ := by
  let S : Set ℕ := {j | b < mass u j}
  obtain ⟨v, _, hv⟩ := exists_larger u hu b
  have hne : S.Nonempty := ⟨v,hv⟩
  let w := sInf S
  have hw : b < mass u w := Nat.sInf_mem hne
  have huw : u < w := by
    by_contra! h
    have hz : mass u w = 0 := by simp [mass, Finset.Ioc_eq_empty_of_le h]
    linarith
  change u < w ∧ b < mass u w ∧ mass u w ≤ b + (w:ℝ)⁻¹
  refine ⟨huw,hw,?_⟩
  have hprev : mass u (w-1) ≤ b := by
    by_contra! hprev
    have hs : w ≤ w-1 := Nat.sInf_le (show w-1 ∈ S from hprev)
    omega
  have hsplit : mass u w = mass u (w-1) + (w:ℝ)⁻¹ := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show w ≠ 0 by omega)
    have huj : u ≤ j := by omega
    have hset : Ioc u (j+1) = insert (j+1) (Ioc u j) := by
      ext i
      simp only [mem_Ioc, mem_insert]
      omega
    rw [hj]
    simp [mass, hset, add_comm]
  rw [hsplit]
  linarith

/-- Each block of mass above one more than doubles its shifted left endpoint. -/
theorem grows (u v : ℕ) (hu : 0 < u) (h : u ≤ v) (hb : 1 < mass u v) : 2*u < v := by
  have hlog := hb.trans_le (log_bounds u v hu h).2
  have he : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)]
  have hv : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hr := he.trans ((Real.lt_log_iff_exp_lt (div_pos hv (by exact_mod_cast hu))).mp hlog)
  exact_mod_cast (lt_div_iff₀ (show (0:ℝ) < u by exact_mod_cast hu)).mp hr

end HarmonicBlocks
#print axioms HarmonicBlocks.exists_larger
