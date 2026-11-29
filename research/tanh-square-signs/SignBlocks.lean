import SquaredTanh

/-! The finite counting and nth sandwich are from Mapika’s A354246 formalization, PR #79821. -/

namespace TanhCrossings
open Filter Topology
open scoped Classical

theorem single_increment {P : ℕ → Prop} {a b : ℕ} (h : ∃! t, a ≤ t ∧ t < b ∧ P t) :
    Nat.count P b = Nat.count P a + 1 := by
  obtain ⟨t, ⟨ha,hb,hp⟩, hu⟩ := h
  have f : (Finset.range (b-a)).filter (fun j => P (a+j)) = {t-a} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    constructor
    · rintro ⟨hj,ht⟩
      have e := hu (a+j) ⟨by omega,by omega,ht⟩
      omega
    · rintro rfl
      exact ⟨by omega,by simpa [Nat.add_sub_of_le ha] using hp⟩
  conv_lhs => rw [show b=a+(b-a) by omega,Nat.count_add]
  rw [Nat.count_eq_card_filter_range (fun j => P (a+j)) (b-a),f,Finset.card_singleton]

theorem slice_location (P : ℕ → Prop) (B : ℕ → ℕ) (K : ℕ)
    (each : ∀ k, K ≤ k → ∃! t, B k ≤ t ∧ t < B (k+1) ∧ P t) :
    ∃ d : ℕ, ∀ j, B (K+j) ≤ Nat.nth P (j+d) ∧ Nat.nth P (j+d) < B (K+j+1) := by
  let d := Nat.count P (B K)
  have ct : ∀ j, Nat.count P (B (K+j)) = j+d := by
    intro j
    induction j with
    | zero => simp [d]
    | succ j ih =>
      have E := single_increment (each (K+j) (by omega))
      rw [ih] at E
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using E
  refine ⟨d, fun j => ?_⟩
  obtain ⟨t,ht,_⟩ := each (K+j) (by omega)
  constructor
  · rw [← ct j]
    exact Nat.le_nth_count' ⟨t,ht.2.2,ht.1⟩
  · apply Nat.nth_lt_of_lt_count
    have E := ct (j+1)
    simpa only [Nat.add_assoc] using (show j+d < Nat.count P (B (K+(j+1))) by omega)

theorem plus_ratio (a : ℕ) : Tendsto (fun n:ℕ => ((n+a:ℕ):ℝ)/n) atTop (𝓝 1) := by
  have H := ((tendsto_const_nhds (x := (a:ℝ))).div_atTop tendsto_natCast_atTop_atTop).const_add 1
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp [h]

theorem shifted_power {B : ℕ → ℕ} {C p : ℝ}
    (h : Tendsto (fun n : ℕ => (B n : ℝ)/(n:ℝ)^p) atTop (𝓝 C)) (k a : ℕ) :
    Tendsto (fun n : ℕ => (B (n+k) : ℝ)/((n+a:ℕ):ℝ)^p) atTop (𝓝 C) := by
  have q := (plus_ratio k).div (plus_ratio a) (by norm_num : (1:ℝ) ≠ 0)
  simp only [div_one] at q
  have v := q.rpow_const (p := p) (Or.inl (by norm_num))
  rw [Real.one_rpow] at v
  have H := (h.comp (tendsto_add_atTop_nat k)).mul v
  rw [mul_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hr : 0<(n:ℝ) := by exact_mod_cast hn
  change (B (n+k):ℝ)/((n+k:ℕ):ℝ)^p * ((((n+k:ℕ):ℝ)/n)/(((n+a:ℕ):ℝ)/n))^p = _
  have ka : (0:ℝ) < (n+k:ℕ) := by exact_mod_cast (by omega : 0<n+k)
  have aa : (0:ℝ) < (n+a:ℕ) := by exact_mod_cast (by omega : 0<n+a)
  rw [div_div_div_cancel_right₀ hr.ne',Real.div_rpow ka.le aa.le]
  field_simp [Real.rpow_pos_of_pos ka p |>.ne',Real.rpow_pos_of_pos aa p |>.ne']

theorem power_of_crossings (P : ℕ → Prop) (B : ℕ → ℕ) (C p : ℝ)
    (hB : Tendsto (fun n : ℕ => (B n : ℝ)/(n:ℝ)^p) atTop (𝓝 C))
    (each : ∀ᶠ k : ℕ in atTop, ∃! t, B k ≤ t ∧ t < B (k+1) ∧ P t) :
    Tendsto (fun n:ℕ => (Nat.nth P (n-1):ℝ)/(n:ℝ)^p) atTop (𝓝 C) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp each
  obtain ⟨d,hd⟩ := slice_location P B K hK
  apply (tendsto_add_atTop_iff_nat (d+1)).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (shifted_power hB K (d+1))
    (shifted_power hB (K+1) (d+1))
  · filter_upwards with n
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    exact_mod_cast (show B (n+K) ≤ Nat.nth P (n+(d+1)-1) by simpa [Nat.add_comm,Nat.add_assoc] using (hd n).1)
  · filter_upwards with n
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    exact_mod_cast (show Nat.nth P (n+(d+1)-1) ≤ B (n+(K+1)) by simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using (hd n).2.le)


/-- A single undecided nonzero term between opposite signs gives exactly one flip. -/
theorem one_flip (f : ℕ → ℝ) {lo u hi : ℕ} (hu : lo < u) (hv : u < hi)
    (hu0 : f u ≠ 0) (left : ∀ j, lo ≤ j → j < u → 0 < f j)
    (right : ∀ j, u < j → j ≤ hi → f j < 0) :
    ∃! t, lo ≤ t ∧ t < hi ∧ f t * f (t+1) < 0 := by
  obtain pos | neg := lt_or_gt_of_ne hu0
  · refine ⟨u-1,⟨by omega,by omega,?_⟩,?_⟩
    · rw [Nat.sub_add_cancel (by omega : 1≤u)]
      exact mul_neg_of_pos_of_neg (left _ (by omega) (by omega)) pos
    · rintro j ⟨jl,jh,h⟩
      by_contra! hh
      by_cases ju : j < u-1
      · exact (not_lt_of_ge (mul_nonneg (left _ jl (by omega)).le (left _ (by omega) (by omega)).le)) h
      · have h0 : f j ≤ 0 := by
          rcases eq_or_lt_of_le (by omega : u ≤ j) with e|e
          · simpa [←e] using pos.le
          · exact (right _ e jh.le).le
        exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos h0 (right _ (by omega) (by omega)).le)) h
  · refine ⟨u,⟨hu.le,hv,mul_neg_of_pos_of_neg neg (right _ (by omega) (by omega))⟩,?_⟩
    · rintro j ⟨jl,jh,h⟩
      by_contra! hh
      by_cases ju : j < u
      · have h0 : 0 ≤ f (j+1) := by
          rcases eq_or_lt_of_le (by omega : j+1≤u) with e|e
          · simpa [e] using neg.le
          · exact (left _ (by omega) e).le
        exact (not_lt_of_ge (mul_nonneg (left _ jl ju).le h0)) h
      · exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (right _ (by omega) jh.le).le
          (right _ (by omega) (by omega)).le)) h
end TanhCrossings

namespace TanhCrossings
open Filter Topology Real OMA.S_oeis_a354425
noncomputable def oscillating (n : ℕ) : ℝ := (-1:ℝ)^n * (A009277 n:ℝ)
theorem sign_pair (n : ℕ) : P n ↔ oscillating n * oscillating (n+1) < 0 := by
  have h : ((-1:ℝ)^n)^2 = 1 := by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have e : oscillating n * oscillating (n+1) = -((A009277 n:ℝ)*A009277 (n+1)) := by
    unfold oscillating
    rw [pow_succ]
    linear_combination -(A009277 n:ℝ)*(A009277 (n+1):ℝ)*h
  rw [e,neg_lt_zero]
  change (SignType.sign (A009277 n) = SignType.sign (A009277 (n+1))) ↔ _
  rw [← Rat.cast_mul, Rat.cast_pos]
  rcases lt_or_gt_of_ne (SquaredTanh.nonzero n) with na|pa <;>
    rcases lt_or_gt_of_ne (SquaredTanh.nonzero (n+1)) with nb|pb
  · simp [sign_neg na,sign_neg nb,mul_pos_of_neg_of_neg na nb]
  · simp [sign_neg na,sign_pos pb,(mul_neg_of_neg_of_pos na pb).not_gt]
  · simp [sign_pos pa,sign_neg nb,(mul_neg_of_pos_of_neg pa nb).not_gt]
  · simp [sign_pos pa,sign_pos pb,mul_pos pa pb]

/-- The analytic input consists of oriented phase blocks with at most one undecided term. -/
theorem limit_of_phase_blocks (B : ℕ → ℕ) (C : ℝ)
    (scale : Tendsto (fun j : ℕ => (B j:ℝ)/(j:ℝ)^(3/2:ℝ)) atTop (𝓝 C))
    (blocks : ∀ᶠ j : ℕ in atTop, ∃ (e : ℝ) (u : ℕ), e ≠ 0 ∧ B j < u ∧ u < B (j+1) ∧
      (∀ i, B j ≤ i → i < u → 0 < e * oscillating i) ∧
      (∀ i, u < i → i ≤ B (j+1) → e * oscillating i < 0)) :
    Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)^(3/2:ℝ)) atTop (𝓝 C) := by
  apply power_of_crossings P B C _ scale
  filter_upwards [blocks] with j hj
  obtain ⟨e,u,he,lo,hi,l,r⟩ := hj
  have nz : oscillating u ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num))
    (by exact_mod_cast SquaredTanh.nonzero u)
  have one := one_flip (fun i => e * oscillating i) lo hi (mul_ne_zero he nz) l r
  have eqv (i : ℕ) : (e*oscillating i)*(e*oscillating (i+1)) < 0 ↔ P i := by
    rw [sign_pair,show (e*oscillating i)*(e*oscillating (i+1)) = e^2 * (oscillating i*oscillating (i+1)) by ring]
    rw [mul_neg_iff]
    simp [(sq_pos_of_ne_zero he), (sq_nonneg e).not_gt]
  simpa only [eqv] using one
end TanhCrossings
#print axioms TanhCrossings.limit_of_phase_blocks
