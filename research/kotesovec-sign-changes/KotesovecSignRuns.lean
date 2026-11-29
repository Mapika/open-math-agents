import OMAStatements.S_oeis_a354399

/-!
# Kotěšovec’s sign-run conjecture
The analytic input is the pair of leading Fejér expansions obtained from the Laguerre
generating function at argument two (Szegő, Orthogonal Polynomials, §8.22). The
nonvanishing input follows independently from the exact 2-adic order of the integers.
This file proves that the sampled oscillation has precisely one strict sign change
in each sufficiently large phase band and inverts its occurrence count.
-/


namespace Kotesovec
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

theorem shifted_quadratic {B : ℕ → ℕ} {C : ℝ}
    (h : Tendsto (fun n : ℕ => (B n : ℝ)/(n:ℝ)^2) atTop (𝓝 C)) (k a : ℕ) :
    Tendsto (fun n : ℕ => (B (n+k) : ℝ)/((n+a:ℕ):ℝ)^2) atTop (𝓝 C) := by
  have ratio := (plus_ratio k).div (plus_ratio a) (by norm_num : (1:ℝ) ≠ 0)
  have H := (h.comp (tendsto_add_atTop_nat k)).mul (ratio.pow 2)
  norm_num at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hr : 0 < (n:ℝ) := by exact_mod_cast hn
  push_cast
  field_simp [hr.ne',show (n:ℝ)+k≠0 by positivity, show (n:ℝ)+a≠0 by positivity]

theorem quadratic_of_crossings (P : ℕ → Prop) (B : ℕ → ℕ) (C : ℝ)
    (hB : Tendsto (fun n : ℕ => (B n : ℝ)/(n:ℝ)^2) atTop (𝓝 C))
    (each : ∀ᶠ k : ℕ in atTop, ∃! t, B k ≤ t ∧ t < B (k+1) ∧ P t) :
    Tendsto (fun n:ℕ => (Nat.nth P (n-1):ℝ)/(n:ℝ)^2) atTop (𝓝 C) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp each
  obtain ⟨d,hd⟩ := slice_location P B K hK
  apply (tendsto_add_atTop_iff_nat (d+1)).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (shifted_quadratic hB K (d+1))
    (shifted_quadratic hB (K+1) (d+1))
  · filter_upwards with n
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (show B (n+K) ≤ Nat.nth P (n+(d+1)-1) by simpa [Nat.add_comm,Nat.add_assoc] using (hd n).1)
  · filter_upwards with n
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (show Nat.nth P (n+(d+1)-1) ≤ B (n+(K+1)) by simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using (hd n).2.le)
end Kotesovec

namespace Kotesovec

theorem unique_switch (f : ℕ → ℝ) {L M N R : ℕ} (lm : L ≤ M) (mn : M ≤ N) (nr : N ≤ R)
    (start : ∀ i : ℕ, L ≤ i → i ≤ M → 0 < f i)
    (last : ∀ i : ℕ, N ≤ i → i ≤ R → f i < 0)
    (down : ∀ i : ℕ, M ≤ i → i < N → f (i+1) < f i)
    (nz : ∀ i : ℕ, L ≤ i → i ≤ R → f i ≠ 0) :
    ∃! i, L ≤ i ∧ i < R ∧ f i*f (i+1) < 0 := by
  classical
  have ex : ∃ i, M ≤ i ∧ f i < 0 := ⟨N,mn,last N le_rfl nr⟩
  let t := Nat.find ex
  have st : M ≤ t ∧ f t < 0 := Nat.find_spec ex
  have tn : t ≤ N := Nat.find_min' ex ⟨mn,last N le_rfl nr⟩
  have mt : M < t := lt_of_le_of_ne st.1 (by
    rintro h; exact (start M lm le_rfl).not_gt (h ▸ st.2))
  have pos (i) (li : L ≤ i) (it : i < t) : 0 < f i := by
    by_cases e : i ≤ M
    · exact start i li e
    · refine lt_of_le_of_ne (le_of_not_gt fun hi => ?_) (nz i li (by omega)).symm
      exact it.not_ge (Nat.find_min' ex ⟨by omega,hi⟩)
  have neg (i) (ti : t ≤ i) (ir : i ≤ R) : f i < 0 := by
    by_cases hi : N ≤ i
    · exact last i hi ir
    · induction i, ti using Nat.le_induction with
      | base => exact st.2
      | succ i ti ih => exact (down i (by omega) (by omega)).trans (ih (by omega) (by omega))
  refine ⟨t-1,⟨by omega,by omega,?_⟩,?_⟩
  · have h := mul_neg_of_pos_of_neg (pos (t-1) (by omega) (by omega)) st.2
    simpa [Nat.sub_add_cancel (show 1 ≤ t by omega)] using h
  · rintro i ⟨li,ir,hi⟩
    by_contra! ne
    rcases lt_or_gt_of_ne ne with lo|lo
    · exact hi.not_ge (mul_nonneg (pos i li (by omega)).le (pos (i+1) (by omega) (by omega)).le)
    · exact hi.not_ge (mul_nonneg_of_nonpos_of_nonpos (neg i (by omega) (by omega)).le (neg (i+1) (by omega) (by omega)).le)
end Kotesovec
namespace OMA.R_oeis_a354399_R1
open Kotesovec OMA.S_oeis_a354399 Filter Topology Real

/-- Nonvanishing prevents a sampled zero from splitting a sign change. -/
def H1 : Prop := ∀ n, A009273 n ≠ 0

/-- The first fixed-argument Fejér asymptotics for the rescaled coefficients and their differences. -/
def H2 : Prop :=
  let coeff (n : ℕ) : ℝ := (-1)^n*(A009273 n:ℝ)*((π/2)^(2*n)/((2*n).factorial:ℝ))
  let angle (n : ℕ) : ℝ := √(8*(n:ℝ))+π/4
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
  Tendsto (fun n:ℕ => (n:ℝ)^(3/4:ℝ)*coeff n-c*cos (angle n)) atTop (𝓝 0) ∧
  Tendsto (fun n:ℕ => (n:ℝ)^(5/4:ℝ)*(coeff n-coeff (n-1))+d*sin (angle n)) atTop (𝓝 0)

end OMA.R_oeis_a354399_R1

namespace OMA.R_oeis_a354399_R1
open Kotesovec OMA.S_oeis_a354399 Filter Topology Real
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354399.main := by
  classical

  let boundary (k : ℕ) (s : ℝ) := ⌊(π^2/8)*((k:ℝ)+s)^2⌋₊
  let angle (n : ℕ) := √(8*(n:ℝ)) + π/4
  let margin := cos (7*π/16)
  have margin_pos : 0 < margin := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

  have cos_margin {x : ℝ} (hl : -(7*π/16)  ≤  x) (hu : x  ≤  7*π/16) : margin  ≤  cos x := by
    rw [←Real.cos_abs]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) (abs_le.mpr ⟨hl,hu⟩)

  have boundary_mono (k : ℕ) {a b:ℝ} (ha : 0  ≤  a) (hab : a  ≤  b) : boundary k a  ≤  boundary k b := by
    unfold boundary
    gcongr

  have boundary_next (k : ℕ) : boundary (k+1) 0 = boundary k 1 := by
    simp [boundary]

  have angle_hi {s : ℝ} {n k : ℕ} (hs : 0 ≤ s) (hn : n  ≤  boundary k s) :
      angle n - k*π  ≤  (s+1/4)*π := by
    have h := (show (n:ℝ)  ≤  boundary k s by exact_mod_cast hn).trans (Nat.floor_le (by positivity))
    have q : √(8*(n:ℝ))  ≤  ((k:ℝ)+s)*π := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity, by nlinarith only [h]⟩
    dsimp [angle]; linarith

  have angle_lo {s : ℝ} {n k : ℕ} (hk : 100 ≤ k) (hs : 0 ≤ s) (hn : boundary k s  ≤  n) :
      (s+1/4-1/32)*π  ≤  angle n-k*π := by
    let a := (k:ℝ)+s
    have ha : 100 ≤ a := by dsimp [a]; exact (show (100:ℝ)  ≤  k by exact_mod_cast hk).trans (by linarith)
    have hn' : (boundary k s : ℝ)  ≤  n := by exact_mod_cast hn
    have hh : (π^2/8)*a^2  <  (n:ℝ)+1 := (Nat.lt_floor_add_one _).trans_le (add_le_add hn' le_rfl)
    have hp : 9  ≤  π^2 := by nlinarith [Real.pi_gt_three]
    have margin' : 8  ≤  π^2*(2*a/32-1/1024) := calc
      8  ≤  9*(2*(100:ℝ)/32-1/1024) := by norm_num
      _  ≤  _ := by gcongr
    have q : (a-1/32)*π  ≤  √(8*(n:ℝ)) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith only [hh,margin']
    dsimp [a,angle] at q ⊢
    linarith

  have boundary_asym : Tendsto (fun n:ℕ => (boundary n 0:ℝ)/(n:ℝ)^2) atTop (𝓝 (π^2/8)) := by
    have ht : Tendsto (fun n:ℕ => (n:ℝ)^2) atTop atTop := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    have A := (tendsto_const_nhds (x:=π^2/8) (f:=atTop (α:=ℕ))).sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht)
    rw [sub_zero] at A
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' A tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have h := Nat.lt_floor_add_one ((π^2/8)*(n:ℝ)^2)
      have hp : 0 < (n:ℝ) := by exact_mod_cast hn
      simp only [boundary,add_zero]
      apply (le_div_iff₀ (by positivity)).2
      field_simp [hp.ne'] at *
      nlinarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hp : 0 < (n:ℝ) := by exact_mod_cast hn
      apply (div_le_iff₀ (by positivity)).2
      simpa [boundary] using Nat.floor_le (by positivity : 0 ≤ (π^2/8)*(n:ℝ)^2)

  have cos_rot (k n : ℕ) : (-1:ℝ)^k * cos (angle n) = cos (angle n-k*π) := by
    conv_lhs => rw [show angle n = angle n-k*π + k*π by ring]
    rw [cos_add_nat_mul_pi]
    rcases neg_one_pow_eq_or (R:=ℝ) k with h|h  <;> rw [h]  <;> ring

  have sin_rot (k n : ℕ) : (-1:ℝ)^k * sin (angle n) = sin (angle n-k*π) := by
    conv_lhs => rw [show angle n = angle n-k*π + k*π by ring,sin_add_nat_mul_pi]
    rcases neg_one_pow_eq_or (R:=ℝ) k with h|h  <;> rw [h]  <;> ring

  have sector (f : ℕ → ℝ) (hnz : ∀ n, f n ≠ 0) (k : ℕ) (hk : 100  ≤  k)
      (pointwise : ∀ n, boundary k 0  ≤  n →
        (margin  ≤  (-1:ℝ)^k * cos (angle n) → 0  <  (-1:ℝ)^k*f n) ∧
        ((-1:ℝ)^k * cos (angle n)  ≤  -margin → (-1:ℝ)^k*f n  <  0) ∧
        (margin  ≤  (-1:ℝ)^k * sin (angle n) → (-1:ℝ)^k*(f n - f (n-1))  <  0)) :
      ∃! i, boundary k 0  ≤  i ∧ i  <  boundary (k+1) 0 ∧ f i*f (i+1) < 0 := by
    let L := boundary k 0
    let M := boundary k (1/8)
    let N := boundary k (3/8)
    let R := boundary (k+1) 0
    have lm : L ≤ M := boundary_mono k (by norm_num) (by norm_num)
    have mn : M ≤ N := boundary_mono k (by norm_num) (by norm_num)
    have nr : N ≤ R := by dsimp [N,R];rw [boundary_next];exact boundary_mono k (by norm_num) (by norm_num)
    let g n := (-1:ℝ)^k*f n
    have left (i) (li : L ≤ i) (im : i ≤ M) : 0 < g i := by
      apply (pointwise i li).1
      rw [cos_rot]
      have A := angle_lo (s:=0) hk (by norm_num) li
      have B := angle_hi (s:=1/8) (by norm_num) im
      exact cos_margin (by linarith [pi_pos]) (by linarith [pi_pos])
    have right (i) (ni : N ≤ i) (ir : i ≤ R) : g i < 0 := by
      apply (pointwise i (lm.trans (mn.trans ni))).2.1
      rw [cos_rot]
      have A := angle_lo (s:=3/8) hk (by norm_num) ni
      have B : angle i - k*π  ≤  (1+1/4)*π := by
        apply angle_hi (by norm_num)
        simpa [R,boundary_next] using ir
      have C := cos_margin (x:=angle i-k*π-π) (by linarith [pi_pos]) (by linarith [pi_pos])
      rw [Real.cos_sub_pi] at C
      linarith only [C]
    have down (i) (mi : M ≤ i) (in' : i < N) : g (i+1) < g i := by
      have A := angle_lo (s:=1/8) hk (by norm_num) (show M ≤ i+1 by omega)
      have B := angle_hi (s:=3/8) (by norm_num) (show i+1 ≤ N by omega)
      have C := cos_margin (x:=π/2 - (angle (i+1)-k*π)) (by linarith [pi_pos]) (by linarith [pi_pos])
      rw [Real.cos_pi_div_two_sub,←sin_rot] at C
      have G := (pointwise (i+1) (by omega)).2.2 C
      simp only [Nat.add_sub_cancel, mul_sub] at G
      exact sub_neg.mp G
    have ht := unique_switch g lm mn nr left right down (fun i _ _ => mul_ne_zero (by simp) (hnz i))
    have eqp (i) : g i*g (i+1) = f i*f (i+1) := by
      dsimp [g]
      rcases neg_one_pow_eq_or (R:=ℝ) k with h|h  <;> rw [h]  <;> ring
    simpa only [eqp,L,R] using ht
  let scale (n : ℕ) : ℝ := (π/2)^(2*n)/((2*n).factorial:ℝ)
  let coeff (n : ℕ) : ℝ := (-1)^n*(A009273 n:ℝ)*scale n

  have scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

  have source_switch {n : ℕ} (h0 : A009273 n ≠ 0) (h1 : A009273 (n+1) ≠ 0) :
      P n ↔ coeff n*coeff (n+1) < 0 := by
    have sig : P n ↔ 0 < A009273 n*A009273 (n+1) := by
      unfold P
      rcases lt_or_gt_of_ne h0 with a|a <;> rcases lt_or_gt_of_ne h1 with b|b
      · simp [sign_eq_neg_one_iff.mpr a,sign_eq_neg_one_iff.mpr b,mul_pos_of_neg_of_neg a b]
      · simp [sign_eq_neg_one_iff.mpr a,sign_eq_one_iff.mpr b,not_lt_of_ge (mul_neg_of_neg_of_pos a b).le]
      · simp [sign_eq_one_iff.mpr a,sign_eq_neg_one_iff.mpr b,not_lt_of_ge (mul_neg_of_pos_of_neg a b).le]
      · simp [sign_eq_one_iff.mpr a,sign_eq_one_iff.mpr b,mul_pos a b]
    have eq : coeff n*coeff (n+1) = -(((A009273 n:ℝ)*(A009273 (n+1):ℝ))*(scale n*scale (n+1))) := by
      unfold coeff;rw [pow_succ]
      rcases neg_one_pow_eq_or (R:=ℝ) n with h|h <;> rw [h] <;> ring
    rw [eq,neg_lt_zero,mul_pos_iff_of_pos_right (mul_pos (scale_pos n) (scale_pos _)),sig]
    exact_mod_cast Iff.rfl

  have analytic_crossings (f : ℕ → ℝ) (hnz : ∀ n, f n ≠ 0)
      {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
      (first : Tendsto (fun n:ℕ => (n:ℝ)^(3/4:ℝ)*f n-c*cos (angle n)) atTop (𝓝 0))
      (second : Tendsto (fun n:ℕ => (n:ℝ)^(5/4:ℝ)*(f n-f (n-1))+d*sin (angle n)) atTop (𝓝 0)) :
      ∀ᶠ k:ℕ in atTop, ∃! i, boundary k 0 ≤ i ∧ i < boundary (k+1) 0 ∧ f i*f (i+1) < 0 := by
    have e1 := (tendsto_order.mp first).1 (-c*margin) (by nlinarith [mul_pos hc margin_pos])
    have e2 := (tendsto_order.mp first).2 (c*margin) (mul_pos hc margin_pos)
    have e3 := (tendsto_order.mp second).1 (-d*margin) (by nlinarith [mul_pos hd margin_pos])
    have e4 := (tendsto_order.mp second).2 (d*margin) (mul_pos hd margin_pos)
    obtain ⟨k0,hk0⟩ := eventually_atTop.mp (((e1.and e2).and e3).and e4)
    filter_upwards [eventually_ge_atTop (max 100 k0)] with k hk
    apply sector f hnz k (by omega)
    intro n hn
    have kk : k ≤ boundary k 0 := by
      unfold boundary
      apply Nat.le_floor
      simp only [add_zero]
      have p : 8 ≤ π^2 := by nlinarith [pi_gt_three]
      have kp : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      calc (k:ℝ) ≤ 1*(k:ℝ)^2 := by nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ k) (sub_nonneg.mpr kp)]
           _ ≤ _ := by gcongr;linarith
    obtain ⟨⟨⟨a,b⟩,g⟩,h⟩ := hk0 n (by omega)
    have p3 : 0 < (n:ℝ)^(3/4:ℝ) := by
      have : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      positivity
    have p5 : 0 < (n:ℝ)^(5/4:ℝ) := by
      have : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      positivity
    try dsimp at a b g h
    rcases neg_one_pow_eq_or (R:=ℝ) k with e|e
    · simp only [e,one_mul]
      refine ⟨fun l => pos_of_mul_pos_right ?_ p3.le,fun l => neg_of_mul_neg_right ?_ p3.le,fun l => neg_of_mul_neg_right ?_ p5.le⟩
      · nlinarith only [a,mul_le_mul_of_nonneg_left l hc.le]
      · nlinarith only [b,mul_le_mul_of_nonneg_left l hc.le]
      · nlinarith only [h,mul_le_mul_of_nonneg_left l hd.le]
    · simp only [e,neg_one_mul]
      refine ⟨fun l => neg_pos.mpr (neg_of_mul_neg_right ?_ p3.le),fun l => neg_lt_zero.mpr (pos_of_mul_pos_right ?_ p3.le),fun l => neg_lt_zero.mpr (pos_of_mul_pos_right ?_ p5.le)⟩
      · nlinarith only [b,mul_le_mul_of_nonneg_left l hc.le]
      · nlinarith only [a,mul_le_mul_of_nonneg_left l hc.le]
      · nlinarith only [g,mul_le_mul_of_nonneg_left l hd.le]
  intro hn
  rintro ⟨c,d,hc,hd,hf,hs⟩
  have nz (n) : coeff n ≠ 0 := by
    unfold coeff
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast hn n)) (scale_pos n).ne'
  apply quadratic_of_crossings P (fun k=>boundary k 0) (π^2/8) boundary_asym
  filter_upwards [analytic_crossings coeff nz hc hd hf hs] with k h
  simpa only [source_switch (hn _) (hn _)] using h
end OMA.R_oeis_a354399_R1
/-!
# No even Taylor coefficient of exp(x tanh x) vanishes

The odd Taylor coefficients of tanh have odd denominator by its differential
equation. Writing x tanh x as x² U with U(0)=1 and linear coefficient zero,
n! times the truncated exponential coefficient of degree 2n is one plus
twice a rational with odd denominator. This proves the nonvanishing step.
-/

namespace Kotesovec

/-- Rationals with odd denominator. -/
def integral : Subring ℚ where
  carrier := {x | ∃ a b : ℤ, Odd b ∧ x*(b:ℚ)=a}
  one_mem' := ⟨1,1,by decide,by norm_num⟩
  zero_mem' := ⟨0,1,by decide,by norm_num⟩
  add_mem' := by
    rintro x y ⟨a,b,hb,xk⟩ ⟨c,d,hd,yk⟩
    refine ⟨a*d+c*b,b*d,hb.mul hd,?_⟩
    push_cast;linear_combination (d:ℚ)*xk+(b:ℚ)*yk
  mul_mem' := by
    rintro x y ⟨a,b,hb,xk⟩ ⟨c,d,hd,yk⟩
    refine ⟨a*c,b*d,hb.mul hd,?_⟩
    push_cast;linear_combination y*(d:ℚ)*xk+(a:ℚ)*yk
  neg_mem' := by
    rintro x ⟨a,b,hb,h⟩
    refine ⟨-a,b,hb,?_⟩;push_cast;linarith

theorem mem_integral_iff (x : ℚ) : x ∈ integral ↔ ∃ a b : ℤ, Odd b ∧ x*(b:ℚ)=a := Iff.rfl

theorem inverse_odd {n : ℕ} (h : Odd n) : (n:ℚ)⁻¹ ∈ integral := by
  refine ⟨1,(n:ℤ),by exact_mod_cast h,?_⟩
  push_cast;field_simp [show (n:ℚ)≠0 by obtain ⟨k,hk⟩:=h;exact_mod_cast (show n≠0 by omega)]

theorem odd_nonzero {a : ℚ} (h : a ∈ integral) : 1+2*a ≠ 0 := by
  rintro eqn
  obtain ⟨c,b,⟨k, hk⟩,hcb⟩ := h
  have hh : (b:ℚ)=-2*(c:ℚ) := by linear_combination (b:ℚ)*eqn - 2*hcb
  have h' : b = -2*c := by exact_mod_cast hh
  omega
end Kotesovec


namespace Kotesovec
open PowerSeries Finset
open OMA.S_oeis_a354399

theorem pow_integral (U : PowerSeries ℚ) (h : ∀ j, coeff j U ∈ integral) (m j : ℕ) :
    coeff j (U^m) ∈ integral := by
  induction m generalizing j with
  | zero => rw [pow_zero,coeff_one];split <;> simp
  | succ m ih =>
    rw [pow_succ,coeff_mul]
    exact integral.sum_mem (fun t _ => integral.mul_mem (ih t.1) (h t.2))

theorem low_powers (U : PowerSeries ℚ) (h0 : coeff 0 U=1) (h1 : coeff 1 U=0) (m:ℕ) :
    coeff 0 (U^m)=1 ∧ coeff 1 (U^m)=0 ∧ coeff 2 (U^m)=m*coeff 2 U := by
  induction m with
  | zero => simp [coeff_one]
  | succ m ih =>
    rw [pow_succ]
    simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      Finset.sum_range_zero,ih.1,ih.2.1,ih.2.2,h0,h1]
    norm_num
    ring

theorem shifted_coef (U : PowerSeries ℚ) (n m : ℕ) :
    coeff (2*n) ((X^2*U)^m) = if m ≤ n then coeff (2*n-2*m) (U^m) else 0 := by
  rw [mul_pow,←pow_mul,coeff_X_pow_mul']
  split_ifs <;> first | rfl | omega

private theorem factor_small {m n : ℕ} (hm : m+2 ≤ n) :
    ∃ t:ℕ, n.factorial = 2*t*m.factorial := by
  obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial hm
  obtain ⟨v,hv⟩ := Nat.even_mul_succ_self (m+1)
  refine ⟨v*k,?_⟩
  rw [hk,Nat.factorial_succ,Nat.factorial_succ]
  change (m+2)*((m+1)*m.factorial)*k = _
  calc _ = ((m+1)*(m+2))*m.factorial*k := by ring
       _ = _ := by rw [hv];ring

private theorem smaller_term (U : PowerSeries ℚ) (hint : ∀ j,coeff j U∈integral)
    (h0 : coeff 0 U=1) (h1 : coeff 1 U=0) {n m : ℕ} (hm : m < n) :
    ∃ t:ℚ, t∈integral ∧ (n.factorial:ℚ)*(coeff (2*n) ((X^2*U)^m)/m.factorial)=2*t := by
  rw [shifted_coef,if_pos hm.le]
  have d : (m.factorial:ℚ) ≠ 0 := by positivity
  by_cases h : m+2 ≤ n
  · obtain ⟨k,hk⟩ := factor_small h
    refine ⟨k*coeff (2*n-2*m) (U^m),integral.mul_mem (by simp) (pow_integral U hint _ _),?_⟩
    rw [hk]; push_cast; field_simp
  · have he : n=m+1 := by omega
    subst n
    rw [show 2*(m+1)-2*m=2 by omega,(low_powers U h0 h1 m).2.2,Nat.factorial_succ]
    obtain ⟨k,hk⟩ := Nat.even_mul_succ_self m
    refine ⟨k*coeff 2 U,integral.mul_mem (by simp) (hint 2),?_⟩
    have hv : (m:ℚ)*(m+1)=k+k := by exact_mod_cast hk
    push_cast
    field_simp [d]
    linear_combination (coeff 2 U)*hv

theorem nonzero_from_slope (U : PowerSeries ℚ) (gU : g=X^2*U) (h0 : coeff 0 U=1)
    (h1 : coeff 1 U=0) (hi : ∀ j,coeff j U∈integral) (n : ℕ) : A009273 n ≠ 0 := by
  let term (m:ℕ) : ℚ := (n.factorial:ℚ)*(coeff (2*n) (g^m)/m.factorial)
  have top : term n=1 := by
    dsimp [term];rw [gU,shifted_coef,if_pos le_rfl,Nat.sub_self,(low_powers U h0 h1 _).1]
    field_simp
  have beyond (m:ℕ) (hm : n < m) : term m=0 := by
    simp [term,gU,shifted_coef,hm.not_ge]
  have sum_eq : ∑ m ∈ range (2*n+1), term m = 1+∑ m ∈ range n, term m := by
    rw [←sum_subset (s₁:=range (n+1)) (s₂:=range (2*n+1)) (range_mono (by omega)) (by
      intro m _ h; exact beyond m (by simpa using h)),sum_range_succ,top,add_comm]
  have small (m) (hm : m∈range n) : ∃ t:ℚ,t∈integral ∧ term m=2*t := by
    simpa [term,gU] using smaller_term U hi h0 h1 (mem_range.mp hm)
  have half : ∀ m∈range n, term m/2∈integral := by
    intro m hm;obtain ⟨t,ht,he⟩ := small m hm;simpa [he] using ht
  have z := odd_nonzero (integral.sum_mem half)
  have hx : ∑ m ∈ range n, term m = 2*∑ m ∈ range n, term m/2 := by
    rw [Finset.mul_sum];apply sum_congr rfl;intro m _;ring
  rw [←hx,←sum_eq] at z
  unfold A009273
  apply mul_ne_zero (by positivity)
  intro hh
  apply z
  dsimp [term]
  rw [←Finset.mul_sum,hh,mul_zero]
end Kotesovec

namespace Kotesovec
open PowerSeries OMA.S_oeis_a354399
theorem nonzero_from_coeff (h0 : coeff 0 g=0) (h1 : coeff 1 g=0) (h2 : coeff 2 g=1)
    (h3 : coeff 3 g=0) (hi : ∀ j, coeff j g ∈ integral) (n : ℕ) : A009273 n ≠ 0 := by
  let U : PowerSeries ℚ := mk (fun k => coeff (k+2) g)
  apply nonzero_from_slope U _ _ _ _ n
  · ext i
    rw [coeff_X_pow_mul']
    split_ifs with h
    · simp [U,coeff_mk,Nat.sub_add_cancel h]
    · interval_cases i <;> assumption
  · simpa [U,coeff_mk] using h2
  · simpa [U,coeff_mk] using h3
  · intro j; simpa [U,coeff_mk] using hi (j+2)
end Kotesovec

namespace Kotesovec
open PowerSeries Finset OMA.S_oeis_a354399
theorem riccati_coeffs (T : PowerSeries ℚ) (hz : constantCoeff T=0)
    (hoe : derivative ℚ T = 1-T^2) (n : ℕ) :
    coeff n T ∈ integral ∧ (Even n → coeff n T=0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply,hz]
      exact ⟨integral.zero_mem,fun _ => rfl⟩
    | succ n =>
      have eqn := congrArg (coeff n) hoe
      rw [coeff_derivative,map_sub,coeff_one,pow_two,coeff_mul] at eqn
      have mem (p : ℕ×ℕ) (hp : p ∈ antidiagonal n) :
          coeff p.1 T*coeff p.2 T ∈ integral := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        exact integral.mul_mem (ih p.1 (by omega)).1 (ih p.2 (by omega)).1
      by_cases ev : Even (n+1)
      · have zero : ∑ p ∈ antidiagonal n,coeff p.1 T*coeff p.2 T = 0 := by
          apply sum_eq_zero
          intro p hp
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rcases ev with ⟨w,hw⟩
          by_cases e : Even p.1
          · rw [(ih p.1 (by omega)).2 e,zero_mul]
          · have e2 : Even p.2 := by
              rw [Nat.even_iff] at e ⊢;omega
            rw [(ih p.2 (by omega)).2 e2,mul_zero]
        have n0 : n≠0 := by intro h;subst n;norm_num at ev
        rw [if_neg n0,zero,sub_zero] at eqn
        have ck : coeff (n+1) T=0 := (mul_eq_zero.mp eqn).resolve_right (by positivity)
        rw [ck];exact ⟨integral.zero_mem,fun _=>rfl⟩
      · have rhs : (if n=0 then (1:ℚ) else 0) - ∑ p ∈ antidiagonal n,coeff p.1 T*coeff p.2 T ∈ integral := by
          apply integral.sub_mem _ (integral.sum_mem mem)
          split <;> simp
        have inv := inverse_odd (Nat.not_even_iff_odd.mp ev)
        have inv' : ((n:ℚ)+1)⁻¹ ∈ integral := by simpa using inv
        refine ⟨?_,fun q=>False.elim (ev q)⟩
        rw [←eqn] at rhs
        simpa [mul_assoc,(by positivity : (n:ℚ)+1≠0)] using integral.mul_mem rhs inv'

theorem nonzero_from_riccati (T : PowerSeries ℚ) (gT : g=X*T) (hz : constantCoeff T=0)
    (hoe : derivative ℚ T = 1-T^2) (n : ℕ) : A009273 n ≠ 0 := by
  have t0 : coeff 0 T=0 := (coeff_zero_eq_constantCoeff_apply _).trans hz
  have q := congrArg (coeff 0) hoe
  rw [coeff_derivative,map_sub,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
    map_pow,hz] at q
  have t1 : coeff 1 T=1 := by simpa using q
  apply nonzero_from_coeff _ _ _ _ _ n
  · rw [gT,coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,zero_mul]
  · simpa [gT] using t0
  · simpa [gT] using t1
  · simpa [gT] using (riccati_coeffs T hz hoe 2).2 (by decide)
  · intro j
    cases j with
    | zero => simp [gT,coeff_zero_eq_constantCoeff_apply]
    | succ j => simpa [gT] using (riccati_coeffs T hz hoe j).1
end Kotesovec


namespace Kotesovec
open PowerSeries OMA.S_oeis_a354399

noncomputable def tanhS : PowerSeries ℚ := sinhS * coshS⁻¹

theorem coshS_zero : constantCoeff coshS=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply]; simp [coshS]

theorem tanhS_zero : constantCoeff tanhS = 0 := by
  rw [tanhS,map_mul,←coeff_zero_eq_constantCoeff_apply sinhS]
  simp [sinhS]

private theorem sinhS_deriv : derivative ℚ sinhS = coshS := by
  ext n
  rw [coeff_derivative]
  simp only [sinhS,coshS,coeff_mk,Nat.odd_add_one,Nat.not_odd_iff_even,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  split_ifs <;> simp_all
  field_simp

private theorem coshS_deriv : derivative ℚ coshS = sinhS := by
  ext n
  rw [coeff_derivative]
  simp only [sinhS,coshS,coeff_mk,Nat.even_add_one,Nat.not_even_iff_odd,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  split_ifs <;> simp_all
  field_simp

theorem tanhS_deriv : derivative ℚ tanhS = 1 - tanhS^2 := by
  have unit : coshS * coshS⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    rw [coshS_zero];norm_num
  rw [tanhS,Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_inv',sinhS_deriv,coshS_deriv]
  linear_combination unit

end Kotesovec

theorem OMA.solution : OMA.R_oeis_a354399_R1.H1 := by
  intro n
  exact Kotesovec.nonzero_from_riccati Kotesovec.tanhS rfl
    Kotesovec.tanhS_zero Kotesovec.tanhS_deriv n

theorem Kotesovec.from_fejer (h : OMA.R_oeis_a354399_R1.H2) : type_of% @OMA.S_oeis_a354399.main :=
  OMA.R_oeis_a354399_R1.main OMA.solution h
