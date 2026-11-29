import ChainGrowth
/-! STATUS: PARTIAL. Bounded-error exponential growth from the strict least-endpoint construction. -/
namespace HarmonicBlocks.Chain
open Filter Real
variable {u : ℕ → ℕ} (h : HarmonicBlocks.Chain u)
include h

/-- Computable bounds on the single limiting growth factor from any consecutive endpoints. -/
theorem growth_interval : ∃ L : ℝ, 2 < L ∧ ∀ n,
    ((u (n+1) : ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ) := by
  obtain ⟨B,_,hB⟩ := h.mass_limit
  refine ⟨exp B, ?_, ?_⟩
  · have h1 : 1 < B := (h.positive_large 0).2.trans_le (hB 0).1
    have := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
    linarith [Real.exp_lt_exp.mpr h1]
  · intro n
    let a : ℝ := u n
    let v : ℝ := u (n+1)
    have ha : 0 < a := by dsimp [a]; exact_mod_cast (h.positive_large n).1
    have hv2 : 2 < v := by
      have hd := h.double_lt n
      have hp := (h.positive_large n).1
      dsimp [v]
      exact_mod_cast (show 2 < u (n+1) by omega)
    have hv : 0 < v := by linarith
    have hn : u n ≤ u (n+1) := by have := h.double_lt n; omega
    have hlog := log_bounds _ _ (h.positive_large n).1 hn
    have hbounds := hB n
    change log ((v+1)/(a+1)) ≤ block u n ∧ block u n ≤ log (v/a) at hlog
    change (v+1)/(a+1) ≤ exp B ∧ exp B ≤ (v+2)/a
    refine ⟨(Real.log_le_iff_le_exp (by positivity)).mp (hlog.1.trans hbounds.1),?_⟩
    have hb : B ≤ log (v/a) + v⁻¹ := hbounds.2.trans (add_le_add hlog.2 (le_refl _))
    have hinv : v⁻¹ < 1 := by rw [inv_lt_one₀ hv]; linarith
    have hx := Real.exp_bound_div_one_sub_of_interval (inv_nonneg.mpr hv.le) hinv
    have hs : 0 < 1-v⁻¹ := by linarith
    have hsq : 1/(1-v⁻¹) ≤ 1+2/v := by
      apply (div_le_iff₀ hs).mpr
      field_simp
      nlinarith
    calc
      exp B ≤ exp (log (v/a) + v⁻¹) := Real.exp_le_exp.mpr hb
      _ = (v/a)*exp v⁻¹ := by rw [Real.exp_add,Real.exp_log (div_pos hv ha)]
      _ ≤ (v/a)*(1+2/v) := mul_le_mul_of_nonneg_left (hx.trans hsq) (by positivity)
      _ = (v+2)/a := by field_simp

/-- All endpoint values stay within two units of one positive exponential. -/
private theorem amplitude {L : ℝ} (hL : 2 < L) (hbounds : ∀ n,
    ((u (n+1) : ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ)) :
    ∃ C : ℝ, 0 < C ∧
    ∀ n, |(u n:ℝ) - C*L^n| ≤ 2 := by
  have hp : 0 < L := by linarith
  let lower (n : ℕ) := ((u n:ℝ)-2)/L^n
  let upper (n : ℕ) := ((u n:ℝ)+2)/L^n
  have hb (n : ℕ) : L*(u n:ℝ) ≤ (u (n+1):ℝ)+2 ∧
      (u (n+1):ℝ)+1 ≤ L*((u n:ℝ)+1) := by
    have hn : (0:ℝ) < u n := by exact_mod_cast (h.positive_large n).1
    exact ⟨(le_div_iff₀ hn).mp (hbounds n).2,
      (div_le_iff₀ (by positivity)).mp (hbounds n).1⟩
  have step (n : ℕ) : lower n ≤ lower (n+1) ∧ upper (n+1) ≤ upper n := by
    dsimp [lower,upper]
    rw [pow_succ]
    constructor
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [← mul_assoc, mul_right_comm _ (L^n) L]
      exact mul_le_mul_of_nonneg_right (by nlinarith [(hb n).1]) (by positivity)
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [← mul_assoc, mul_right_comm _ (L^n) L]
      exact mul_le_mul_of_nonneg_right (by nlinarith [(hb n).2]) (by positivity)
  have hm := monotone_nat_of_le_succ fun n => (step n).1
  have ha := antitone_nat_of_succ_le fun n => (step n).2
  have hlu (i j : ℕ) : lower i ≤ upper j := calc
    _ ≤ lower (max i j) := hm (le_max_left _ _)
    _ ≤ upper (max i j) := by
      dsimp [lower,upper]; apply div_le_div_of_nonneg_right <;> first | linarith | positivity
    _ ≤ _ := ha (le_max_right _ _)
  have hbd : BddAbove (Set.range lower) := ⟨upper 0,by rintro _ ⟨i,rfl⟩; exact hlu i 0⟩
  let C := ⨆ i, lower i
  have hlo (n : ℕ) : lower n ≤ C := le_ciSup hbd n
  have hhi (n : ℕ) : C ≤ upper n := ciSup_le fun i => hlu i n
  refine ⟨C,?_,?_⟩
  · have hu : 2 < u 1 := by have hd : 2*u 0 < u 1 := h.double_lt 0; have := h.first_pos; omega
    have hur : (2:ℝ) < u 1 := by exact_mod_cast hu
    exact (div_pos (sub_pos.mpr hur) (pow_pos hp 1)).trans_le (hlo 1)
  · intro n
    have hh := (div_le_iff₀ (pow_pos hp n)).mp (hlo n)
    have hl := (le_div_iff₀ (pow_pos hp n)).mp (hhi n)
    exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Both the certified intervals and the bounded-error model use the same growth factor. -/
theorem bounded_exponential : ∃ L C : ℝ, 2 < L ∧ 0 < C ∧
    (∀ n, ((u (n+1) : ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ)) ∧
    ∀ n, |(u n:ℝ) - C*L^n| ≤ 2 := by
  obtain ⟨L,hL,hb⟩ := h.growth_interval
  obtain ⟨C,hC,herr⟩ := h.amplitude hL hb
  exact ⟨L,C,hL,hC,hb,herr⟩

end HarmonicBlocks.Chain
#print axioms HarmonicBlocks.Chain.bounded_exponential
