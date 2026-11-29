import OMAStatements.S_oeis_a225920
import OMAStatements.S_oeis_a225921
import OMAStatements.S_oeis_a225922

/-! STATUS: PARTIAL. The integer sequences of Kimberling A225920, A225921 and
A225922, registrations #71004, #60588, #71012. For any tail of an integer
sequence satisfying a rational recurrence, the integral solution module gives
a monic integer annihilator. A bounded-error model A L^n then forces L to be an
algebraic integer and every other Q-conjugate to have modulus at most one.
The spectral criterion is classical in Boyd's 1979 Pisot-sequence analysis.
Here the hypotheses and original recurrence quantifiers are explicit. -/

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
