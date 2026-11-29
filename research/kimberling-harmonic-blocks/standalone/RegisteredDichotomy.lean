import OMAStatements.S_oeis_a225920
import OMAStatements.S_oeis_a225921
import OMAStatements.S_oeis_a225922

/-! STATUS: PARTIAL. Kimberling's three registered harmonic-block problems
(#71004, #60588, #71012). From each original recurrence conjecture alone,
the actual unshifted quotient limit is an algebraic integer greater than two
and has the precise Pisot or Salem conjugate profile. This includes all
finite endpoint enclosures for one and the same limit. The classical
Pisot-sequence antecedent is D. W. Boyd, Astérisque 61 (1979), §§4–5.
The original nonrecurrence conclusion also needs the separate exclusions
for these three harmonic limits. -/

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

namespace HarmonicBlocks
open Finset

def qmass (c lo hi : ℕ) : ℚ := ∑ j ∈ Ioc lo hi, 1 / ((j : ℚ) + c)

theorem cast_qmass (c lo hi : ℕ) : ((qmass c lo hi : ℚ) : ℝ) = mass (lo+c) (hi+c) := by
  unfold qmass mass
  rw [Rat.cast_sum]
  simp only [one_div]
  simp_rw [← Ico_add_one_add_one_eq_Ioc]
  convert sum_Ico_add' (fun j : ℕ => (j : ℝ)⁻¹) (lo+1) (hi+1) c using 1 <;>
    simp [Nat.cast_add, Nat.add_right_comm]

theorem shift_least (c lo : ℕ) (hpos : 0 < lo+c) (b : ℚ) (hb : 0 ≤ b) :
    sInf {k : ℕ | b < qmass c lo k} + c =
      sInf {j : ℕ | (b:ℝ) < mass (lo+c) j} := by
  let w := sInf {j : ℕ | (b:ℝ) < mass (lo+c) j}
  have hw := overshoot (lo+c) hpos (b:ℝ) (by exact_mod_cast hb)
  have hwc : c ≤ w := by have := hw.1; change lo+c < w at this; omega
  have hwlt : (b:ℝ) < mass (lo+c) w := hw.2.1
  have hm (k : ℕ) : b < qmass c lo k ↔ (b:ℝ) < mass (lo+c) (k+c) := by
    rw [← cast_qmass]
    exact_mod_cast Iff.rfl
  have hmem : w-c ∈ {k : ℕ | b < qmass c lo k} :=
    (hm _).mpr (by simpa [Nat.sub_add_cancel hwc] using hwlt)
  have hlow := Nat.sInf_le hmem
  have hab := Nat.sInf_mem (Set.nonempty_of_mem hmem)
  have hup := Nat.sInf_le (s := {j : ℕ | (b:ℝ) < mass (lo+c) j}) ((hm _).mp hab)
  change _ = w
  change w ≤ _ at hup
  omega

end HarmonicBlocks

namespace HarmonicBlocks
open Filter Finset

noncomputable def block (u : ℕ → ℕ) (n : ℕ) : ℝ := mass (u n) (u (n+1))

structure Chain (u : ℕ → ℕ) : Prop where
  first_pos : 0 < u 0
  first_mass : 1 < block u 0
  next (n : ℕ) : u (n+2) = sInf {k : ℕ | block u n < mass (u (n+1)) k}

namespace Chain
variable {u : ℕ → ℕ} (h : Chain u)
include h

theorem positive_large (n : ℕ) : 0 < u n ∧ 1 < block u n := by
  induction n with
  | zero => exact ⟨h.first_pos,h.first_mass⟩
  | succ n ih =>
    have huv : u n < u (n+1) := by
      by_contra! hh
      have hz : block u n = 0 := by simp [block,mass,Ioc_eq_empty_of_le hh]
      linarith [ih.2]
    have hv := ih.1.trans huv
    have hs := overshoot (u (n+1)) hv (block u n) (by linarith [ih.2])
    change 0 < u (n+1) ∧ 1 < mass (u (n+1)) (u (n+2))
    rw [h.next n]
    exact ⟨hv,ih.2.trans hs.2.1⟩

theorem double_lt (n : ℕ) : 2*u n < u (n+1) := by
  have hb := h.positive_large n
  apply grows _ _ hb.1 _ hb.2
  by_contra! hh
  have hz : block u n = 0 := by simp [block,mass,Ioc_eq_empty_of_le hh.le]
  linarith [hb.2]

theorem increment (n : ℕ) : block u n < block u (n+1) ∧
    block u (n+1) ≤ block u n + (u (n+2) : ℝ)⁻¹ := by
  have hs := overshoot (u (n+1)) (h.positive_large _).1 (block u n)
    (by linarith [(h.positive_large n).2])
  change block u n < mass (u (n+1)) (u (n+2)) ∧
    mass (u (n+1)) (u (n+2)) ≤ block u n + (u (n+2) : ℝ)⁻¹
  rw [h.next n]
  exact hs.2

/-- A finite error bound, valid at every index, for the limiting block sum. -/
theorem mass_limit : ∃ B : ℝ, Tendsto (block u) atTop (nhds B) ∧
    ∀ n, block u n ≤ B ∧ B ≤ block u n + (u (n+1) : ℝ)⁻¹ := by
  let upper (n : ℕ) := block u n + (u (n+1) : ℝ)⁻¹
  have hm : Monotone (block u) := monotone_nat_of_le_succ fun n => (h.increment n).1.le
  have ha : Antitone upper := by
    apply antitone_nat_of_succ_le
    intro n
    have h2 : (2:ℝ)*(u (n+1):ℝ) < u (n+2) := by exact_mod_cast h.double_lt (n+1)
    have hp : (0:ℝ) < u (n+1) := by exact_mod_cast (h.positive_large (n+1)).1
    have hq : (0:ℝ) < u (n+2) := by exact_mod_cast (h.positive_large (n+2)).1
    have hi : (2:ℝ) / (u (n+2):ℝ) ≤ 1 / (u (n+1):ℝ) :=
      (div_le_div_iff₀ hq hp).mpr (by linarith)
    dsimp [upper]
    simp only [div_eq_mul_inv,one_mul] at hi
    linarith [(h.increment n).2]
  have hlu (i j : ℕ) : block u i ≤ upper j := by
    calc
      _ ≤ block u (max i j) := hm (le_max_left _ _)
      _ ≤ upper (max i j) := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := ha (le_max_right _ _)
  have hb : BddAbove (Set.range (block u)) := ⟨upper 0, by rintro _ ⟨i,rfl⟩; exact hlu i 0⟩
  exact ⟨_, tendsto_atTop_ciSup hm hb, fun n => ⟨le_ciSup hb n,ciSup_le fun i => hlu i n⟩⟩

end Chain
end HarmonicBlocks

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

namespace HarmonicBlocks
open Finset
private theorem qnonneg (c lo hi : ℕ) : 0 ≤ qmass c lo hi := by
  unfold qmass
  positivity

private theorem next_eq (c lo hi : ℕ) (hc : 0 < c) :
    sInf {k : ℕ | qmass c lo hi < qmass c hi k} + c =
      sInf {j : ℕ | mass (lo+c) (hi+c) < mass (hi+c) j} := by
  rw [shift_least c hi (by omega) _ (qnonneg ..),cast_qmass]

private theorem first (c : ℕ) :
    1 < mass (1+c) (sInf {k : ℕ | 1 < qmass c 1 k} + c) := by
  rw [shift_least c 1 (by omega) 1 (by norm_num)]
  simp only [Rat.cast_one]
  exact (overshoot (1+c) (by omega) 1 (by norm_num)).2.1

open OMA in
theorem registered_five : Chain (fun n => S_oeis_a225920.a (n+1)+5) := by
  let a := S_oeis_a225920.a
  refine ⟨by decide, ?_, ?_⟩
  · exact first 5
  · intro n
    exact next_eq 5 (a (n+1)) (a (n+2)) (by decide)

open OMA in
theorem registered_seven : Chain (fun n => S_oeis_a225922.a (n+1)+7) := by
  let a := S_oeis_a225922.a
  refine ⟨by decide, ?_, ?_⟩
  · exact first 7
  · intro n
    exact next_eq 7 (a (n+1)) (a (n+2)) (by decide)

open OMA.S_oeis_a225921 in
theorem registered_six : Chain (fun n => a (n+1)+6) := by
  have hpair (n : ℕ) : a (n+1) = (pairSeq n).1 := by simp [a]
  refine ⟨by decide, ?_, ?_⟩
  · change 1 < mass (1+6) (14+6)
    rw [← cast_qmass]
    exact_mod_cast (show (1:ℚ) < qmass 6 1 14 by decide +kernel)
  · intro n
    simp only [hpair,block]
    change (sInf {k : ℕ | qmass 6 (pairSeq n).1 (pairSeq n).2 <
        qmass 6 (pairSeq n).2 k}) + 6 = _
    exact next_eq 6 (pairSeq n).1 (pairSeq n).2 (by decide)

end HarmonicBlocks

namespace HarmonicBlocks
open Filter

def Growth (a : ℕ → ℕ) (c : ℕ) : Prop := ∃ L C : ℝ, 2 < L ∧ 0 < C ∧
    (∀ n : ℕ, |(a (n+1):ℝ) + c - C*L^n| ≤ 2) ∧
    (∀ n : ℕ, ((a (n+2):ℝ)+c+1)/((a (n+1):ℝ)+c+1) ≤ L ∧
      L ≤ ((a (n+2):ℝ)+c+2)/((a (n+1):ℝ)+c)) ∧
    Tendsto (fun n : ℕ => (a (n+1):ℝ)/L^n) atTop (nhds C) ∧
    Tendsto (fun n : ℕ => (a (n+2):ℝ)/(a (n+1):ℝ)) atTop (nhds L)

theorem Chain.source_growth {a : ℕ → ℕ} {c : ℕ}
    (h : Chain (fun n => a (n+1)+c)) : Growth a c := by
  obtain ⟨L,C,hL,hC,hbounds,herr⟩ := h.bounded_exponential
  simp only [Nat.cast_add] at hbounds herr
  have hp : 0 < L := by linarith
  have hlim : Tendsto (fun n : ℕ => (a (n+1):ℝ)/L^n) atTop (nhds C) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (g := fun n : ℕ => (2+(c:ℝ))/L^n)
    · intro n
      have he := abs_le.mp (herr n)
      have hc : (0:ℝ) ≤ c := by positivity
      have ha : |(a (n+1):ℝ) - C*L^n| ≤ 2 + c := abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩
      have heq : (a (n+1):ℝ)/L^n - C = ((a (n+1):ℝ)-C*L^n)/L^n := by field_simp
      rw [Real.norm_eq_abs,heq,abs_div,abs_of_pos (pow_pos hp n)]
      exact div_le_div_of_nonneg_right ha (pow_pos hp n).le
    · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < L))
  refine ⟨L,C,hL,hC,herr,hbounds,hlim,?_⟩
  have hnext := (hlim.comp (tendsto_add_atTop_nat 1)).mul_const L
  have hr := hnext.div hlim hC.ne'
  have ht : C*L/C = L := by field_simp
  rw [ht] at hr
  apply hr.congr'
  filter_upwards with n
  change ((a (n+2):ℝ)/L^(n+1)*L)/((a (n+1):ℝ)/L^n) = _
  rw [pow_succ]
  by_cases hz : (a (n+1):ℝ) = 0
  · simp [hz]
  · field_simp

theorem registered_growth :
    Growth OMA.S_oeis_a225920.a 5 ∧ Growth OMA.S_oeis_a225921.a 6 ∧
      Growth OMA.S_oeis_a225922.a 7 :=
  ⟨registered_five.source_growth,registered_six.source_growth,registered_seven.source_growth⟩

end HarmonicBlocks

namespace HarmonicSpectral

def Eventual (a : ℕ → ℕ) : Prop :=
  ∃ d : ℕ, ∃ c : Fin d → ℚ, ∃ N : ℕ, ∀ n ≥ N,
      (a (n+d) : ℚ) = ∑ i : Fin d, c i * a (n+i)

theorem source_five (h : type_of% @OMA.S_oeis_a225920.main) :
    Eventual OMA.S_oeis_a225920.a := by
  obtain ⟨d,c,hc⟩ := h
  exact ⟨d,c,1,hc⟩

theorem source_six : (type_of% @OMA.S_oeis_a225921.main) ↔
    Eventual OMA.S_oeis_a225921.a := Iff.rfl

theorem source_seven (h : type_of% @OMA.S_oeis_a225922.main) :
    Eventual OMA.S_oeis_a225922.a := by
  obtain ⟨d,c,hc⟩ := h
  exact ⟨d,c,1,hc⟩

theorem original_disproofs
    (h5 : ¬Eventual OMA.S_oeis_a225920.a)
    (h6 : ¬Eventual OMA.S_oeis_a225921.a)
    (h7 : ¬Eventual OMA.S_oeis_a225922.a) :
    ¬ (type_of% @OMA.S_oeis_a225920.main) ∧
    ¬ (type_of% @OMA.S_oeis_a225921.main) ∧
    ¬ (type_of% @OMA.S_oeis_a225922.main) :=
  ⟨fun h => h5 (source_five h), fun h => h6 (source_six.mp h), fun h => h7 (source_seven h)⟩

end HarmonicSpectral

namespace HarmonicSpectral
open Polynomial
open scoped BigOperators

def solves {d : ℕ} (c : Fin d → ℚ) (s : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (s (n+d) : ℚ) = ∑ j : Fin d, c j * s (n+j)

private def solutions {d : ℕ} (c : Fin d → ℚ) : Submodule ℤ (ℕ → ℤ) where
  carrier := {s | solves c s}
  zero_mem' := by simp [solves]
  add_mem' := by
    intro a b ha hb n
    simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
    rw [ha n,hb n]
  smul_mem' := by
    intro a b hb n
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    rw [hb n, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

private def initial {d : ℕ} (c : Fin d → ℚ) : solutions c →ₗ[ℤ] (Fin d → ℤ) where
  toFun s j := s.val j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem initial_injective {d : ℕ} (c : Fin d → ℚ) :
    Function.Injective (initial c) := by
  intro a b hab
  apply Subtype.ext
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < d
    · exact congrFun hab ⟨n,hn⟩
    · let k := n-d
      have hkd : k+d=n := by omega
      have hh : (a.val (k+d) : ℚ) = (b.val (k+d) : ℚ) := by
        rw [a.property k,b.property k]
        apply Finset.sum_congr rfl
        intro j _
        rw [ih (k+j) (by have := j.isLt; omega)]
      rw [hkd] at hh
      exact_mod_cast hh

private def shift {d : ℕ} (c : Fin d → ℚ) : Module.End ℤ (solutions c) where
  toFun s := ⟨fun n => s.val (n+1),fun n => by simpa [Nat.add_right_comm] using s.property (n+1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shift_pow {d : ℕ} (c : Fin d → ℚ) (i : ℕ) (s : solutions c) (n : ℕ) :
    ((shift c ^ i) s).val n = s.val (n+i) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (ih (n+1)).trans (by rw [show n+1+i = n+(i+1) by omega])

private theorem apply_poly {d : ℕ} (c : Fin d → ℚ) (p : ℤ[X]) (s : solutions c) (n : ℕ) :
    ((aeval (shift c) p) s).val n = ∑ i ∈ p.support, p.coeff i * s.val (n+i) := by
  rw [aeval_def, eval₂_eq_sum]
  change ((p.sum fun i b => (algebraMap ℤ (Module.End ℤ (solutions c))) b * shift c ^ i) s).val n = _
  unfold Polynomial.sum
  simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (p.coeff i) * ((shift c ^ i) s).val n = _
  rw [shift_pow]

/-- The original cutoff is preserved even when the rational companion map itself
does not preserve the full integer lattice. -/
theorem integral_tail {d N : ℕ} (c : Fin d → ℚ) (a : ℕ → ℤ)
    (ha : ∀ n ≥ N, (a (n+d) : ℚ) = ∑ j : Fin d, c j * a (n+j)) :
    ∃ p : ℤ[X], p.Monic ∧ ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0 := by
  let : Module.Finite ℤ (solutions c) := Module.Finite.of_injective (initial c) (initial_injective c)
  obtain ⟨p,hp,hz⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℤ (shift c)
  refine ⟨p,hp,?_⟩
  let s : solutions c := ⟨fun k => a (N+k),fun k => by simpa [Nat.add_assoc] using ha (N+k) (by omega)⟩
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [s, Nat.add_assoc, hz] using (apply_poly c p s k).symm

end HarmonicSpectral

namespace HarmonicSpectral
open Filter Topology Polynomial
open scoped BigOperators

theorem root_of_tail {a : ℕ → ℤ} {L A : ℝ} (hL : L ≠ 0) (hA : A ≠ 0)
    (lim : Tendsto (fun n : ℕ => (a n : ℝ)/L^n) atTop (𝓝 A))
    {N : ℕ} {p : ℤ[X]} (hz : ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0) :
    aeval L p = 0 := by
  have hi (i : ℕ) : Tendsto (fun n : ℕ => (a (n+i) : ℝ)/L^n) atTop (𝓝 (A*L^i)) := by
    have ht : Tendsto (fun n : ℕ => n+i) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ => Nat.le_add_right n i) tendsto_id
    apply ((lim.comp ht).mul_const (L^i)).congr'
    filter_upwards with n
    change (a (n+i) : ℝ)/L^(n+i)*L^i = _
    rw [pow_add]
    field_simp
  have hs := tendsto_finsetSum p.support (fun i _ => (hi i).const_mul ((p.coeff i : ℤ) : ℝ))
  have he : (fun n : ℕ => ∑ i ∈ p.support, (p.coeff i : ℝ) * ((a (n+i) : ℝ)/L^n))
      =ᶠ[atTop] fun _ => (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : ∑ i ∈ p.support, (p.coeff i : ℝ) * a (n+i) = 0 := by exact_mod_cast hz n hn
    simp only [← mul_div_assoc, ← Finset.sum_div, hh, zero_div]
  have hh := tendsto_nhds_unique hs (tendsto_const_nhds.congr' he.symm)
  have h : aeval L p * A = 0 := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum, Finset.sum_mul]
    convert hh using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [eq_intCast]
    ring
  exact (mul_eq_zero.mp h).resolve_right hA

theorem integral_of_limit {d N : ℕ} (c : Fin d → ℚ) (a : ℕ → ℤ)
    (ha : ∀ n ≥ N, (a (n+d) : ℚ) = ∑ j : Fin d, c j * a (n+j))
    {L A : ℝ} (hL : L ≠ 0) (hA : A ≠ 0)
    (lim : Tendsto (fun n : ℕ => (a n : ℝ)/L^n) atTop (𝓝 A)) :
    IsIntegral ℤ L := by
  obtain ⟨p,hp,hz⟩ := integral_tail c a ha
  exact ⟨p,hp,root_of_tail hL hA lim hz⟩

end HarmonicSpectral

namespace HarmonicSpectral
open Polynomial
open scoped BigOperators

def forward : Module.End ℂ (ℕ → ℂ) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def act (p : ℂ[X]) (s : ℕ → ℂ) := (aeval forward p) s

theorem act_apply (p : ℂ[X]) (s : ℕ → ℂ) (n : ℕ) :
    act p s n = ∑ i ∈ p.support, p.coeff i * s (n+i) := by
  have hp (i n : ℕ) : (forward^i) s n = s (n+i) := by
    induction i generalizing n with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply]
      exact (ih (n+1)).trans (by rw [show n+1+i = n+(i+1) by omega])
  rw [act, aeval_def, eval₂_eq_sum]
  unfold Polynomial.sum
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (p.coeff i) * ((forward ^ i) s n) = _
  rw [hp]

theorem act_product (p q : ℂ[X]) (s : ℕ → ℂ) : act (p*q) s = act p (act q s) := by
  simp [act, map_mul, Module.End.mul_apply]

theorem act_linear (z : ℂ) (s : ℕ → ℂ) (n : ℕ) :
    act (X-C z) s n = s (n+1)-z*s n := by
  simp [act,forward,LinearMap.sub_apply]

theorem exp_act (p : ℂ[X]) (A L : ℂ) (n : ℕ) :
    act p (fun i => A*L^i) n = p.eval L*(A*L^n) := by
  simp only [act_apply, eval_eq_sum, Polynomial.sum, Finset.sum_mul, pow_add]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- If q kills the leading exponential, its action on any sequence within
bounded distance of that exponential is uniformly bounded. -/
theorem act_bounded (p : ℂ[X]) {A L : ℂ} {s : ℕ → ℂ} {K : ℝ}
    (hs : ∀ n, ‖s n-A*L^n‖ ≤ K) (hp : p.eval L = 0) :
    ∃ B : ℝ, ∀ n, ‖act p s n‖ ≤ B := by
  refine ⟨∑ i ∈ p.support, ‖p.coeff i‖*K,fun n => ?_⟩
  have he := exp_act p A L n
  rw [hp,zero_mul] at he
  have hh : act p s n = ∑ i ∈ p.support, p.coeff i * (s (n+i)-A*L^(n+i)) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    rw [← act_apply p s n, ← act_apply p (fun i => A*L^i) n, he,sub_zero]
  rw [hh]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hs (n+i)) (norm_nonneg _))

/-- A factor (X-z) of an annihilator is removable if |z|>1, as soon as its
cofactor vanishes at the leading exponential. -/
theorem remove_factor {p : ℂ[X]} {z A L : ℂ} {s : ℕ → ℂ} {K : ℝ}
    (hs : ∀ n, ‖s n-A*L^n‖ ≤ K) (hp : p.eval L = 0) (hz : 1 < ‖z‖)
    (ann : act ((X-C z)*p) s = 0) : act p s = 0 := by
  rw [act_product] at ann
  have hg (n : ℕ) : act p s n = z^n * act p s 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := congrFun ann n
      rw [act_linear] at h
      change act p s (n+1) - z*act p s n = 0 at h
      rw [sub_eq_zero.mp h, ih, pow_succ]
      ring
  obtain ⟨B,hB⟩ := act_bounded p hs hp
  have h0 : act p s 0 = 0 := by
    by_contra hne
    have ho := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hz)
      (B/‖act p s 0‖+1)).exists
    obtain ⟨n,hn⟩ := ho
    have hc := hB n
    rw [hg n,norm_mul,norm_pow] at hc
    have := (le_div_iff₀ (norm_pos_iff.mpr hne)).mpr hc
    linarith
  funext n
  simp [hg n,h0]

end HarmonicSpectral

namespace HarmonicSpectral
open Polynomial
open scoped BigOperators

theorem leading_root {s : ℕ → ℂ} {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (hs : ∀ n, ‖s n-A*L^n‖ ≤ K) {p : ℂ[X]} (ha : act p s = 0) :
    p.eval L = 0 := by
  let r n := s n-A*L^n
  have hr (n : ℕ) : ‖act p r n‖ ≤ ∑ i ∈ p.support, ‖p.coeff i‖*K := by
    rw [act_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hs (n+i)) (norm_nonneg _))
  have he (n : ℕ) : act p r n = -(p.eval L*(A*L^n)) := by
    change ((aeval forward p) (s-fun j => A*L^j)) n = _
    rw [map_sub, Pi.sub_apply]
    change act p s n-act p (fun j => A*L^j) n = _
    rw [ha,exp_act,Pi.zero_apply,zero_sub]
  by_contra hp
  have hpos : 0 < ‖p.eval L‖*‖A‖ := mul_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hA)
  obtain ⟨n,hn⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hL)
    ((∑ i ∈ p.support, ‖p.coeff i‖*K)/(‖p.eval L‖*‖A‖)+1)).exists
  have hh := hr n
  rw [he, norm_neg, norm_mul, norm_mul, norm_pow, ← mul_assoc] at hh
  have hdiv : ‖L‖^n ≤ (∑ i ∈ p.support, ‖p.coeff i‖*K)/(‖p.eval L‖*‖A‖) := (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hh)
  linarith

end HarmonicSpectral

namespace HarmonicSpectral
open Polynomial
open scoped BigOperators

theorem act_range (p : ℂ[X]) (s : ℕ → ℂ) (n d : ℕ) (hd : p.natDegree ≤ d) :
    act p s n = ∑ i ∈ Finset.range (d+1), p.coeff i * s (n+i) := by
  rw [act_apply]
  apply Finset.sum_subset
  · intro i hi
    have := le_natDegree_of_ne_zero (mem_support_iff.mp hi)
    simp only [Finset.mem_range]
    omega
  · intro i _ hi
    simp [notMem_support_iff.mp hi]

theorem rational_annihilator (a : ℕ → ℤ) (p : ℂ[X]) (hp : p.Monic)
    (ha : act p (fun n => (a n : ℂ)) = 0) :
    ∃ q : ℚ[X], q.Monic ∧ q.natDegree = p.natDegree ∧
      act (q.map (algebraMap ℚ ℂ)) (fun n => (a n : ℂ)) = 0 := by
  classical
  let inc : ℚ →ₗ[ℚ] ℂ := Algebra.linearMap ℚ ℂ
  obtain ⟨f,hf⟩ := inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr Rat.cast_injective)
  have h1 : f 1 = 1 := by simpa [inc] using LinearMap.congr_fun hf 1
  let q : ℚ[X] := ⟨⟨p.toFinsupp.coeff.mapRange f f.map_zero⟩⟩
  have hq (i) : q.coeff i = f (p.coeff i) := rfl
  have lead : q.coeff p.natDegree = 1 := by rw [hq,hp.coeff_natDegree,h1]
  have deg : q.natDegree = p.natDegree := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [lead]; exact one_ne_zero)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [hq,coeff_eq_zero_of_natDegree_lt hi,map_zero]
  refine ⟨q,?_,deg,?_⟩
  · change q.coeff q.natDegree = 1
    rwa [deg]
  · funext n
    rw [act_range _ _ n p.natDegree (by simp [deg])]
    simp only [coeff_map, eq_ratCast, Pi.zero_apply]
    have e := congrFun ha n
    rw [act_range _ _ n p.natDegree le_rfl] at e
    have ef := congrArg f e
    simp only [map_sum, Pi.zero_apply, map_zero] at ef
    have ed : (∑ i ∈ Finset.range (p.natDegree+1), q.coeff i * (a (n+i) : ℚ)) = 0 := by
      convert ef using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [hq, mul_comm (f _) _, ← smul_eq_mul, ← map_smul]
      congr 1
      simp [Algebra.smul_def, mul_comm]
    exact_mod_cast ed

end HarmonicSpectral

namespace HarmonicSpectral
open Polynomial
open scoped BigOperators

theorem conjugate_bound (a : ℕ → ℤ) {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (hs : ∀ n, ‖(a n : ℂ)-A*L^n‖ ≤ K)
    (hann : ∃ p : ℂ[X], p.Monic ∧ act p (fun n => (a n : ℂ)) = 0)
    {z : ℂ} (hconj : IsConjRoot ℚ L z) (hne : z ≠ L) : ‖z‖ ≤ 1 := by
  classical
  let admiss (n : ℕ) := ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ act p (fun j => (a j : ℂ)) = 0
  have hex : ∃ n, admiss n := by
    obtain ⟨p,hp,hh⟩ := hann
    exact ⟨_,p,hp,rfl,hh⟩
  obtain ⟨p,hp,hpd,hpa⟩ := Nat.find_spec hex
  obtain ⟨q,hq,hqd,hqa⟩ := rational_annihilator a p hp hpa
  let M := q.map (algebraMap ℚ ℂ)
  have hm : M.Monic := hq.map _
  have dM : M.natDegree = Nat.find hex := by simp [M,hqd,hpd]
  have hML : M.eval L = 0 := leading_root hA hL hs hqa
  have hqL : aeval L q = 0 := by simpa [M,eval_map,aeval_def] using hML
  obtain ⟨g,hg⟩ := minpoly.dvd ℚ L hqL
  have hqz : aeval z q = 0 := by rw [hg,map_mul,hconj.aeval_eq_zero,zero_mul]
  have hMz : M.eval z = 0 := by simpa [M,eval_map,aeval_def] using hqz
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hMz
  have hrMonic : r.Monic := by
    have hh : M.leadingCoeff = 1 := hm
    change r.leadingCoeff = 1
    simpa [hr, leadingCoeff_mul] using hh
  have hrL : r.eval L = 0 := by
    rw [hr,eval_mul,eval_sub,eval_X,eval_C] at hML
    exact (mul_eq_zero.mp hML).resolve_left (sub_ne_zero.mpr hne.symm)
  by_contra! hz
  have hkill := remove_factor hs hrL hz (by rw [← hr]; exact hqa)
  have hmin := Nat.find_min' hex (show admiss r.natDegree from ⟨r,hrMonic,rfl,hkill⟩)
  rw [hr,natDegree_mul (X_sub_C_ne_zero _) hrMonic.ne_zero,natDegree_X_sub_C] at dM
  omega

theorem conjugate_of_recurrence {d N : ℕ} (c : Fin d → ℚ) (a : ℕ → ℤ)
    (ha : ∀ n ≥ N, (a (n+d) : ℚ) = ∑ j : Fin d, c j * a (n+j))
    {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (hs : ∀ n ≥ N, ‖(a n : ℂ)-A*L^n‖ ≤ K)
    {z : ℂ} (hz : IsConjRoot ℚ L z) (hne : z ≠ L) : ‖z‖ ≤ 1 := by
  let b n := a (N+n)
  have h0 : L ≠ 0 := by intro he; norm_num [he] at hL
  have hb (n) : ‖(b n : ℂ)-(A*L^N)*L^n‖ ≤ K := by
    simpa [b,pow_add,mul_assoc] using hs (N+n) (by omega)
  apply conjugate_bound b (mul_ne_zero hA (pow_ne_zero _ h0)) hL hb _ hz hne
  obtain ⟨p,hp,hann⟩ := integral_tail c a ha
  refine ⟨p.map (Int.castRingHom ℂ),hp.map _,?_⟩
  funext n
  rw [act_apply, support_map_of_injective _ Int.cast_injective]
  simp only [coeff_map,Int.coe_castRingHom,Pi.zero_apply]
  have hh := hann (N+n) (by omega)
  change (∑ i ∈ p.support, (p.coeff i : ℂ) * (a (N+(n+i)) : ℂ)) = 0
  simp only [← Nat.add_assoc]
  exact_mod_cast hh

end HarmonicSpectral

namespace HarmonicSpectral
open Polynomial
open scoped BigOperators

theorem spectrum {a : ℕ → ℕ} (hr : Eventual a)
    {A L : ℂ} {K : ℝ} {start : ℕ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (happrox : ∀ n ≥ start, ‖(a n : ℂ)-A*L^n‖ ≤ K) :
    IsIntegral ℤ L ∧ ∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → ‖z‖ ≤ 1 := by
  obtain ⟨d,c,M,hrec⟩ := hr
  let N := max start M
  let b n := (a n : ℤ)
  have hre (n : ℕ) (hn : N ≤ n) : (b (n+d) : ℚ) = ∑ j : Fin d, c j * b (n+j) := by
    simpa [b] using hrec n ((le_max_right start M).trans hn)
  have happ (n : ℕ) (hn : N ≤ n) : ‖(b n : ℂ)-A*L^n‖ ≤ K := by
    simpa [b] using happrox n ((le_max_left start M).trans hn)
  refine ⟨?_, fun z hz hne => conjugate_of_recurrence c b hre hA hL happ hz hne⟩
  obtain ⟨p,hp,hann⟩ := integral_tail c b hre
  have hkill : act (p.map (Int.castRingHom ℂ)) (fun j => (b (N+j) : ℂ)) = 0 := by
    funext n
    rw [act_apply, support_map_of_injective _ Int.cast_injective]
    simp only [coeff_map, Int.coe_castRingHom, Pi.zero_apply, ← Nat.add_assoc]
    exact_mod_cast hann (N+n) (by omega)
  have h0 : L ≠ 0 := by intro he; norm_num [he] at hL
  have ha (n) : ‖(b (N+n) : ℂ)-(A*L^N)*L^n‖ ≤ K := by
    simpa [pow_add,mul_assoc] using happ (N+n) (by omega)
  refine ⟨p,hp,?_⟩
  simpa [aeval_def,eval_map] using leading_root (mul_ne_zero hA (pow_ne_zero _ h0)) hL ha hkill

def GrowthConstraint (a : ℕ → ℕ) : Prop :=
  ∀ (A L : ℂ) (K : ℝ) (start : ℕ), A ≠ 0 → 1 < ‖L‖ →
    (∀ n ≥ start, ‖(a n : ℂ)-A*L^n‖ ≤ K) →
      IsIntegral ℤ L ∧ ∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → ‖z‖ ≤ 1

/-- Each original source conjecture forces the constraint on every genuine
bounded-error exponential model for that same source sequence. -/
theorem three_spectra :
    ((type_of% @OMA.S_oeis_a225920.main) → GrowthConstraint OMA.S_oeis_a225920.a) ∧
    ((type_of% @OMA.S_oeis_a225921.main) → GrowthConstraint OMA.S_oeis_a225921.a) ∧
    ((type_of% @OMA.S_oeis_a225922.main) → GrowthConstraint OMA.S_oeis_a225922.a) := by
  have go (a : ℕ → ℕ) (he : Eventual a) : GrowthConstraint a :=
    fun _ _ _ _ hA hL h => spectrum he hA hL h
  exact ⟨fun h => go _ (source_five h), fun h => go _ (source_six.mp h),
    fun h => go _ (source_seven h)⟩

end HarmonicSpectral

namespace HarmonicSpectral
open Polynomial
open scoped ComplexConjugate

private theorem reverse_at {p : ℚ[X]} {z : ℂ} (hz : z ≠ 0) :
    aeval z p.reverse = 0 ↔ aeval z⁻¹ p = 0 := by
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  simpa [aeval_def, invOf_eq_inv] using eval₂_reverse_eq_zero_iff (algebraMap ℚ ℂ) z⁻¹ p

private theorem unit_conj_inv {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ := by
  have hi : Complex.normSq z = 1 := by rw [← Complex.sq_norm,hz]; norm_num
  simp [Complex.inv_def,hi]

/-- A single unit-modulus conjugate makes the entire set of conjugates
invariant under inversion. -/
theorem paired {L w : ℂ} (hL : IsIntegral ℚ L) (hpos : L ≠ 0)
    (hw : IsConjRoot ℚ L w) (hn : ‖w‖ = 1) :
    ∀ z : ℂ, IsConjRoot ℚ L z → IsConjRoot ℚ L z⁻¹ := by
  let p := minpoly ℚ L
  have hw0 : w ≠ 0 := by intro h; simp [h] at hn
  have hcon : IsConjRoot ℚ w (conj w) :=
    isConjRoot_of_algEquiv w (Complex.conjAe.restrictScalars ℚ)
  have hw' : IsConjRoot ℚ L w⁻¹ := by simpa only [unit_conj_inv hn] using hw.trans hcon
  have hwR : aeval w p.reverse = 0 := (reverse_at hw0).mpr hw'.aeval_eq_zero
  obtain ⟨q,hq⟩ := minpoly.dvd ℚ w hwR
  have hwp : minpoly ℚ w = p := hw.symm
  rw [hwp] at hq
  intro z hz
  have hz0 : z ≠ 0 := by intro hh; subst z; exact hpos (by simpa using hz)
  apply isConjRoot_of_aeval_eq_zero hL
  apply (reverse_at hz0).mp
  rw [show (minpoly ℚ L).reverse = p*q from hq, map_mul]
  exact mul_eq_zero_of_left hz.aeval_eq_zero _

/-- The actual Pisot/Salem alternatives, expressed by the moduli of every
conjugate. In the Salem case there is a unit-modulus conjugate, the reciprocal
is conjugate, and all conjugates off the two real candidates have modulus one. -/
theorem dichotomy {L : ℂ} (hi : IsIntegral ℚ L) (hL : 1 < ‖L‖)
    (bound : ∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → ‖z‖ ≤ 1) :
    (∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → ‖z‖ < 1) ∨
    ((∃ w : ℂ, IsConjRoot ℚ L w ∧ ‖w‖ = 1) ∧ IsConjRoot ℚ L L⁻¹ ∧
      ∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1) := by
  by_cases h : ∃ w : ℂ, IsConjRoot ℚ L w ∧ ‖w‖ = 1
  · obtain ⟨w,hw,hn⟩ := h
    have hL0 : L ≠ 0 := by intro hz; norm_num [hz] at hL
    have invs := paired hi hL0 hw hn
    refine Or.inr ⟨⟨w,hw,hn⟩,invs L IsConjRoot.refl,?_⟩
    intro z hz ha hb
    have hz0 : z ≠ 0 := by intro he; subst z; exact hL0 (by simpa using hz)
    have hneq : z⁻¹ ≠ L := by intro e; apply hb; rw [← e,inv_inv]
    have hbound := bound _ (invs z hz) hneq
    rw [norm_inv] at hbound
    exact (bound z hz ha).antisymm ((inv_le_one₀ (norm_pos_iff.mpr hz0)).mp hbound)
  · exact Or.inl fun z hz hn => lt_of_le_of_ne (bound z hz hn) (fun he => h ⟨z,hz,he⟩)

end HarmonicSpectral

namespace HarmonicSpectral
open Filter

def Alternatives (L : ℂ) : Prop :=
  (∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → ‖z‖ < 1) ∨
    ((∃ w : ℂ, IsConjRoot ℚ L w ∧ ‖w‖ = 1) ∧ IsConjRoot ℚ L L⁻¹ ∧
      ∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1)

/-- The ratio is the original consecutive-term limit. The same witness obeys all
finite shifted endpoint intervals, and the alternatives use actual Q-conjugacy. -/
def SourceAlternatives (a : ℕ → ℕ) (c : ℕ) : Prop :=
  ∃ L : ℝ, 2 < L ∧
    (∀ n : ℕ, ((a (n+2):ℝ)+c+1)/((a (n+1):ℝ)+c+1) ≤ L ∧
      L ≤ ((a (n+2):ℝ)+c+2)/((a (n+1):ℝ)+c)) ∧
    Tendsto (fun n : ℕ => (a (n+2):ℝ)/(a (n+1):ℝ)) atTop (nhds L) ∧
    IsIntegral ℤ (L:ℂ) ∧ Alternatives L

theorem of_growth {a : ℕ → ℕ} {c : ℕ} (hr : Eventual a) (hg : HarmonicBlocks.Growth a c) :
    SourceAlternatives a c := by
  obtain ⟨L,C,hL,hC,he,hi,_,hq⟩ := hg
  have hpos : 0 < L := by linarith
  have hh (n : ℕ) (hn : 1 ≤ n) :
      ‖(a n : ℂ)-((C/L:ℝ):ℂ)*(L:ℂ)^n‖ ≤ 2+c := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hbound := abs_le.mp (he j)
    have heq : (C/L)*L^(j+1)=C*L^j := by rw [pow_succ]; field_simp
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,heq]
    exact abs_le.mpr ⟨by linarith [hbound.1], by linarith [hbound.2, Nat.cast_nonneg (α:=ℝ) c]⟩
  have hL' : 1 < ‖(L:ℂ)‖ := by simpa [Real.norm_eq_abs,abs_of_pos hpos] using (show 1 < L by linarith)
  have hc' : ((C/L:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hC.ne' hpos.ne')
  obtain ⟨hint,hb⟩ := spectrum hr hc' hL' hh
  exact ⟨L,hL,hi,hq,hint,dichotomy (hint.tower_top : IsIntegral ℚ (L:ℂ)) hL' hb⟩

theorem registered_alternatives :
    ((type_of% @OMA.S_oeis_a225920.main) → SourceAlternatives OMA.S_oeis_a225920.a 5) ∧
    ((type_of% @OMA.S_oeis_a225921.main) → SourceAlternatives OMA.S_oeis_a225921.a 6) ∧
    ((type_of% @OMA.S_oeis_a225922.main) → SourceAlternatives OMA.S_oeis_a225922.a 7) :=
  ⟨fun h => of_growth (source_five h) HarmonicBlocks.registered_growth.1,
   fun h => of_growth (source_six.mp h) HarmonicBlocks.registered_growth.2.1,
   fun h => of_growth (source_seven h) HarmonicBlocks.registered_growth.2.2⟩

end HarmonicSpectral
