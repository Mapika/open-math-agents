import OMAStatements.S_oeis_a365468

/-!
STATUS: PARTIAL

# Four-row binomial minors for Hardinian square arrays

The array model and its asymptotic constant are due to Dougherty-Bliss and
Kauers, Electronic Journal of Combinatorics 31(2) (2024), Section 3.
The finite reindexing below proves the order-four instance of de Bruijn's
Pfaffian summation formula. Binomial convolution reduces each entry to one
short interval. The second-order expansion, a Wallis limit, and uniform
finite-difference bounds prove the full local hypothesis of the parent.
The final theorem derives the registered asymptotic from the exact enumerative
identity H1 as its sole premise. The original registration is OEIS A365468.
See https://arxiv.org/abs/2309.00487 and the accompanying fixed-r proof.
-/
namespace Hardinian
open Filter Topology BigOperators Polynomial

theorem poly_geom (P : ℝ[X]) {q : ℝ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => P.eval (n : ℝ) * q^n := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq' => simpa only [Polynomial.eval_add, add_mul] using hp.add hq'
  | monomial k a =>
    simpa only [Polynomial.eval_monomial, mul_assoc] using
      (summable_pow_mul_geometric_of_norm_lt_one k hq).mul_left a

private theorem telescoped (P : ℝ[X]) {f : ℕ → ℝ} {q : ℝ} (hq : ‖q‖ < 1)
    (he : ∀ n : ℕ, f n = P.eval (n:ℝ) - q * P.eval ((n:ℝ)+1)) :
    HasSum (fun n : ℕ => f n * q^n) (P.eval 0) := by
  let g : ℕ → ℝ := fun n => P.eval (n:ℝ) * q^n
  have h : Summable g := poly_geom P hq
  have h' := (summable_nat_add_iff 1).2 h
  have hv : (∑' n, g n) - (∑' n, g (n+1)) = P.eval 0 := by
    rw [h.tsum_eq_zero_add]
    simp [g]
  rw [← hv]
  apply (h.hasSum.sub h'.hasSum).congr_fun
  intro n
  simp only [he, g, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private theorem join {α β : Type} {f : α × β → ℝ} {g : α → ℝ} {v : ℝ}
    (hf : 0 ≤ f) (hx : ∀ a, HasSum (fun b => f (a,b)) (g a)) (hg : HasSum g v) :
    HasSum f v := by
  have he : ∀ a, ∑' b, f (a,b) = g a := fun a => (hx a).tsum_eq
  have hs : Summable f := (summable_prod_of_nonneg hf).2
    ⟨fun a => (hx a).summable, by simpa only [he] using hg.summable⟩
  rw [← hg.tsum_eq, ← funext he, ← hs.tsum_prod]
  exact hs.hasSum


private abbrev Gaps := ℕ × ℕ × ℕ × ℕ

/-- Vandermonde of the four ordered deficits x, x+y+1, x+y+z+2, x+y+z+w+3. -/
private def deltaG (y z w : ℝ) : ℝ :=
  (y+1)*(z+1)*(w+1)*(y+z+2)*(z+w+2)*(y+z+w+3)

private noncomputable def gapWeight (g : Gaps) : ℝ :=
  (1/4:ℝ)^6 * (1/256:ℝ)^g.1 * (1/64:ℝ)^g.2.1 *
    (1/16:ℝ)^g.2.2.1 * (1/4:ℝ)^g.2.2.2

private noncomputable def gapDelta (g : Gaps) : ℝ := deltaG g.2.1 g.2.2.1 g.2.2.2

private noncomputable def cert1 (y z : ℝ) : ℝ[X] :=
  C ((4 / 3) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2)) * X^6 + C ((8 / 3) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * (y + (2 * z) + 7)) * X^5 + C ((4 / 9) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((3 * (y ^ 2)) + (18 * y * z) + (64 * y) + (18 * (z ^ 2)) + (134 * z) + 259)) * X^4 + C ((8 / 27) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((9 * (y ^ 2) * z) + (33 * (y ^ 2)) + (27 * y * (z ^ 2)) + (216 * y * z) + (437 * y) + (18 * (z ^ 3)) + (225 * (z ^ 2)) + (949 * z) + 1406)) * X^3 + C ((4 / 27) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((9 * (y ^ 2) * (z ^ 2)) + (90 * (y ^ 2) * z) + (201 * (y ^ 2)) + (18 * y * (z ^ 3)) + (288 * y * (z ^ 2)) + (1386 * y * z) + (2236 * y) + (9 * (z ^ 4)) + (198 * (z ^ 3)) + (1485 * (z ^ 2)) + (4964 * z) + 6568)) * X^2 + C ((32 / 81) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((9 * (y ^ 2) * (z ^ 2)) + (63 * (y ^ 2) * z) + (120 * (y ^ 2)) + (18 * y * (z ^ 3)) + (207 * y * (z ^ 2)) + (846 * y * z) + (1264 * y) + (9 * (z ^ 4)) + (144 * (z ^ 3)) + (918 * (z ^ 2)) + (2831 * z) + 3616)) * X^1 + C ((16 / 243) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((45 * (y ^ 2) * (z ^ 2)) + (288 * (y ^ 2) * z) + (528 * (y ^ 2)) + (90 * y * (z ^ 3)) + (954 * y * (z ^ 2)) + (3744 * y * z) + (5504 * y) + (45 * (z ^ 4)) + (666 * (z ^ 3)) + (4077 * (z ^ 2)) + (12352 * z) + 15680)) * X^0

private noncomputable def stage1 (y z : ℝ) : ℝ :=
  ((16 / 243) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((45 * (y ^ 2) * (z ^ 2)) + (288 * (y ^ 2) * z) + (528 * (y ^ 2)) + (90 * y * (z ^ 3)) + (954 * y * (z ^ 2)) + (3744 * y * z) + (5504 * y) + (45 * (z ^ 4)) + (666 * (z ^ 3)) + (4077 * (z ^ 2)) + (12352 * z) + 15680))

private theorem sum1 (y z : ℝ) :
    HasSum (fun w : ℕ => ((deltaG y z w)^2) * (1/4:ℝ)^w) (stage1 y z) := by
  have h := telescoped (cert1 y z) (f := fun w : ℕ => (deltaG y z w)^2) (q := 1/4)
    (by norm_num) (by
      intro w
      simp [cert1, deltaG]
      ring)
  convert h using 1
  simp [cert1, stage1]

private noncomputable def cert2 (y : ℝ) : ℝ[X] :=
  C ((256 / 81) * ((y + 1) ^ 2)) * X^8 + C ((1024 / 243) * ((y + 1) ^ 2) * ((3 * y) + 16)) * X^7 + C ((512 / 729) * ((y + 1) ^ 2) * ((27 * (y ^ 2)) + (327 * y) + 919)) * X^6 + C ((512 / 729) * ((y + 1) ^ 2) * ((18 * (y ^ 3)) + (405 * (y ^ 2)) + (2613 * y) + 5120)) * X^5 + C ((256 / 2187) * ((y + 1) ^ 2) * ((27 * (y ^ 4)) + (1278 * (y ^ 3)) + (15561 * (y ^ 2)) + (70806 * y) + 107803)) * X^4 + C ((512 / 6561) * ((y + 1) ^ 2) * ((351 * (y ^ 4)) + (9216 * (y ^ 3)) + (80514 * (y ^ 2)) + (288705 * y) + 362656)) * X^3 + C ((256 / 6561) * ((y + 1) ^ 2) * ((2241 * (y ^ 4)) + (43650 * (y ^ 3)) + (308673 * (y ^ 2)) + (932160 * y) + 1018048)) * X^2 + C ((16384 / 19683) * ((y + 1) ^ 2) * ((135 * (y ^ 4)) + (2286 * (y ^ 3)) + (14373 * (y ^ 2)) + (38982 * y) + 39040)) * X^1 + C ((16384 / 59049) * ((y + 1) ^ 2) * ((189 * (y ^ 4)) + (3006 * (y ^ 3)) + (17865 * (y ^ 2)) + (45888 * y) + 44096)) * X^0

private noncomputable def stage2 (y : ℝ) : ℝ :=
  ((16384 / 59049) * ((y + 1) ^ 2) * ((189 * (y ^ 4)) + (3006 * (y ^ 3)) + (17865 * (y ^ 2)) + (45888 * y) + 44096))

private theorem sum2 (y : ℝ) :
    HasSum (fun z : ℕ => (stage1 y z) * (1/16:ℝ)^z) (stage2 y) := by
  have h := telescoped (cert2 y) (f := fun z : ℕ => stage1 y z) (q := 1/16)
    (by norm_num) (by
      intro z
      simp [cert2, stage1]
      ring)
  convert h using 1
  simp [cert2, stage2]

private noncomputable def cert3  : ℝ[X] :=
  C (1048576 / 19683) * X^6 + C (2097152 / 2187) * X^5 + C (45088768 / 6561) * X^4 + C (4332716032 / 177147) * X^3 + C (2675965952 / 59049) * X^2 + C (268435456 / 6561) * X^1 + C (22817013760 / 1594323) * X^0

private noncomputable def stage3  : ℝ :=
  (22817013760 / 1594323)

private theorem sum3  :
    HasSum (fun y : ℕ => (stage2 y) * (1/64:ℝ)^y) (stage3 ) := by
  have h := telescoped (cert3 ) (f := fun y : ℕ => stage2 y) (q := 1/64)
    (by norm_num) (by
      intro y
      simp [cert3, stage2]
      ring)
  convert h using 1
  simp [cert3, stage3]

theorem geometric_normalization :
    HasSum (fun g : Gaps => gapWeight g * gapDelta g ^ 2)
      (144 * 4^10 / 3^16 : ℝ) := by
  let F (y z w : ℕ) : ℝ := deltaG y z w ^ 2 * (1/4:ℝ)^w
  let G (y : ℕ) (zw : ℕ × ℕ) : ℝ := F y zw.1 zw.2 * (1/16:ℝ)^zw.1
  let H (g : ℕ × ℕ × ℕ) : ℝ := G g.1 g.2 * (1/64:ℝ)^g.1
  have sz (y : ℕ) : HasSum (G y) (stage2 y) := by
    apply join (g := fun z : ℕ => stage1 y z * (1/16:ℝ)^z) _ _ (sum2 y)
    · intro a
      dsimp [G,F]
      positivity
    · intro z
      exact (sum1 y z).mul_right _
  have sy : HasSum H stage3 := by
    apply join (g := fun y : ℕ => stage2 y * (1/64:ℝ)^y) _ _ sum3
    · intro a
      dsimp [H,G,F]
      positivity
    · intro y
      exact (sz y).mul_right _
  have sx := hasSum_geometric_of_lt_one (r := (1/256:ℝ)) (by norm_num) (by norm_num)
  have st := sx.mul_left ((1/4:ℝ)^6 * stage3)
  have hex : HasSum (fun g : Gaps => H g.2 * ((1/4:ℝ)^6*(1/256:ℝ)^g.1))
      (((1/4:ℝ)^6 * stage3) * (1-1/256)⁻¹) := by
    apply join (g := fun x : ℕ => ((1/4:ℝ)^6 * stage3) * (1/256:ℝ)^x) _ _ st
    · intro g
      dsimp [H,G,F]
      positivity
    · intro x
      rw [show ((1/4:ℝ)^6 * stage3) * (1/256:ℝ)^x = stage3 * ((1/4:ℝ)^6*(1/256:ℝ)^x) by ring]
      exact sy.mul_right _
  convert hex using 1
  · ext g
    dsimp [gapWeight,gapDelta,H,G,F]
    ring
  · norm_num [stage3]

end Hardinian


namespace Hardinian
open Filter Topology BigOperators

private def deficits (g : Gaps) : Fin 4 → ℕ :=
  ![g.1+g.2.1+g.2.2.1+g.2.2.2+3, g.1+g.2.1+g.2.2.1+2, g.1+g.2.1+1, g.1]

private noncomputable def binomialMass (k i : ℕ) : ℝ := (k.choose i : ℝ) / 2^k

private noncomputable def minorMass (N : ℕ) (g : Gaps) : ℝ := by
  classical
  exact if deficits g 0 ≤ N then
    ∑ i ∈ (Finset.univ : Finset (Fin 4 → Fin (N+1))).filter StrictMono,
      Matrix.det (fun a b : Fin 4 => binomialMass (N-deficits g a) (i b).val)
    else 0

end Hardinian

namespace Hardinian
open Filter Topology BigOperators

private noncomputable def height (g : Gaps) : ℝ :=
  ((g.1:ℝ)+1)^16 * ((g.2.1:ℝ)+1)^16 * ((g.2.2.1:ℝ)+1)^16 * ((g.2.2.2:ℝ)+1)^16

private theorem sum_bound (C : ℝ) :
    Summable fun g : Gaps => gapWeight g * (C * height g)^2 := by
  let F (q : ℝ) (j : ℕ) := ((j:ℝ)+1)^32 * q^j
  have hf {q : ℝ} (hq : ‖q‖ < 1) : Summable (F q) := by
    apply (poly_geom ((Polynomial.X + 1)^32) hq).congr
    intro n
    dsimp only [F]
    rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have nn {q : ℝ} (h : 0 ≤ q) : 0 ≤ F q := by intro i; dsimp [F]; positivity
  have s := (hf (q := 1/256) (by norm_num)).mul_of_nonneg
    ((hf (q := 1/64) (by norm_num)).mul_of_nonneg
      ((hf (q := 1/16) (by norm_num)).mul_of_nonneg (hf (q := 1/4) (by norm_num))
        (nn (by norm_num)) (nn (by norm_num)))
      (nn (by norm_num)) (fun u => mul_nonneg (nn (by norm_num) _) (nn (by norm_num) _)))
    (nn (by norm_num)) (fun u => mul_nonneg (nn (by norm_num) _)
      (mul_nonneg (nn (by norm_num) _) (nn (by norm_num) _)))
  apply (s.mul_left ((1/4:ℝ)^6*C^2)).congr
  intro g
  dsimp only [F, height, gapWeight]
  simp only [mul_pow, ← pow_mul, show 16 * 2 = 32 by decide]
  generalize (g.1:ℝ) + 1 = a
  generalize (g.2.1:ℝ) + 1 = b
  generalize (g.2.2.1:ℝ) + 1 = c
  generalize (g.2.2.2:ℝ) + 1 = d
  ring

end Hardinian

namespace OMA.R_oeis_a365468_R1
open Hardinian Filter Topology

/-- Path enumeration of the source in terms of sums of Pascal minors. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
    (OMA.S_oeis_a365468.a n : ℝ) = (256:ℝ)^n / 4^8 *
      ∑' g : Gaps, gapWeight g * minorMass (n-2) g ^ 2

/-- The local binomial-minor limit and a uniform degree bound for ordered row deficits. -/
def H2 : Prop :=
  (∀ g : Gaps, Tendsto (fun n : ℕ => (n:ℝ)^3 * minorMass (n-2) g) atTop
    (𝓝 (gapDelta g / (24*Real.pi)))) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 6 ≤ n → ∀ g : Gaps,
    |(n:ℝ)^3 * minorMass (n-2) g| ≤ C*height g)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365468.main := by
  intro h₁ h₂
  rcases h₂ with ⟨point, C, hc, env⟩
  let f (n : ℕ) (g : Gaps) := gapWeight g * ((n:ℝ)^3 * minorMass (n-2) g)^2
  have hd := tendsto_tsum_of_dominated_convergence (f := f) (Hardinian.sum_bound C)
    (fun g => tendsto_const_nhds.mul ((point g).pow 2)) (by
      filter_upwards [eventually_ge_atTop 6] with n hn
      intro g
      have hw : 0 ≤ gapWeight g := by dsimp [gapWeight]; positivity
      have ne := env n hn g
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans ne)).mpr ne
        |> (by simpa only [sq_abs] using ·)) hw)
  have normalize : (∑' g : Gaps, gapWeight g * (gapDelta g / (24*Real.pi))^2) =
      (144 * 4^10 / 3^16 : ℝ) / (24*Real.pi)^2 := by
    simp_rw [div_pow, ← mul_div_assoc]
    rw [tsum_div_const, geometric_normalization.tsum_eq]
  rw [normalize] at hd
  let L : ℝ := (144 * 4^10 / 3^16 : ℝ) / (24*Real.pi)^2
  have hL : L ≠ 0 := by dsimp [L]; positivity
  change Tendsto (fun n => ∑' g, f n g) atTop (𝓝 L) at hd
  have hquot : Tendsto (fun n => (∑' g, f n g) / L) atTop (𝓝 1) := by
    simpa only [div_self hL] using (hd.div_const L)
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply hquot.congr'
  filter_upwards [eventually_ge_atTop 6] with n hn
  change (∑' g, f n g) / L = (OMA.S_oeis_a365468.a n : ℝ) /
    ((2^2 / (3^16 * Real.pi^2)) * (256:ℝ)^n / (n:ℝ)^6)
  have hr : ∀ g, f n g = (n:ℝ)^6 * (gapWeight g * minorMass (n-2) g^2) := by
    intro g; dsimp [f]; ring
  simp_rw [hr]
  rw [tsum_mul_left, h₁ n hn]
  have hpos : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  dsimp [L]
  field_simp [Real.pi_ne_zero,hpos]
  ring

end OMA.R_oeis_a365468_R1

namespace Hardinian.Four
open Finset
private def ordered {α : Type*} [LinearOrder α] (x : Fin 4 → α) : Bool :=
  decide (x 0 < x 1 ∧ x 1 < x 2 ∧ x 2 < x 3)

theorem ordered_iff {α : Type*} [LinearOrder α] (x : Fin 4 → α) :
    ordered x = true ↔ StrictMono x := by
  simp only [ordered, decide_eq_true_eq]
  constructor
  · intro ⟨a,b,c⟩
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> assumption
  · intro h
    exact ⟨h (by decide), h (by decide), h (by decide)⟩

private def sgn {α : Type*} [LinearOrder α] (a b : α) : ℤ :=
  if a < b then 1 else if b < a then -1 else 0

private def coeff {α : Type*} [LinearOrder α] (x : Fin 4 → α) : ℤ :=
  ∑ σ : Equiv.Perm (Fin 4), if ordered (x ∘ σ) then (Equiv.Perm.sign σ : ℤ) else 0

private def pf {R : Type*} [Ring R] (b : Fin 4 → Fin 4 → R) :=
  b 0 1 * b 2 3 - b 0 2 * b 1 3 + b 0 3 * b 1 2

private def rank {α : Type*} [LinearOrder α] (x : Fin 4 → α) (a : Fin 4) : Fin 4 :=
  ⟨(univ.filter (fun i => x i < x a)).card, by
    have : (univ.filter (fun i => x i < x a)) ⊂ univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨by simp, ?_⟩
      intro he
      have : a ∈ univ.filter (fun i => x i < x a) := by rw [he]; exact mem_univ _
      simp at this
    simpa using card_lt_card this⟩

private theorem rank_lt {α : Type*} [LinearOrder α] (x : Fin 4 → α) (a b) :
    rank x a < rank x b ↔ x a < x b := by
  have mono : ∀ i j, x i < x j → rank x i < rank x j := by
    intro i j h
    change (univ.filter (fun k => x k < x i)).card < (univ.filter (fun k => x k < x j)).card
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans h⟩
    · intro eq
      have hi : i ∈ univ.filter (fun k => x k < x j) := by simp [h]
      rw [← eq] at hi
      simp at hi
  refine ⟨fun h => ?_, mono _ _⟩
  rcases lt_trichotomy (x a) (x b) with h'|h'|h'
  · exact h'
  · have he : rank x a = rank x b := by unfold rank; ext; simp [h']
    exact False.elim ((ne_of_lt h) he)
  · exact False.elim (asymm h (mono _ _ h'))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem finite_sign : ∀ x : Fin 4 → Fin 4,
    coeff x = pf (fun i j => sgn (x i) (x j)) := by decide +kernel

theorem coeff_eq {α : Type*} [LinearOrder α] (x : Fin 4 → α) :
    coeff x = pf (fun i j => sgn (x i) (x j)) := by
  simpa only [coeff, ordered, Function.comp_apply, rank_lt, pf, sgn, decide_eq_true_eq]
    using finite_sign (rank x)

end Hardinian.Four

namespace Hardinian.Four
open Finset

theorem reindex {α : Type*} [LinearOrder α] [Fintype α] (f : Fin 4 → α → ℝ) :
    (∑ i ∈ (univ : Finset (Fin 4 → α)).filter (fun i => ordered i),
      Matrix.det (Matrix.of fun a b : Fin 4 => f a (i b))) =
      ∑ x : Fin 4 → α, (coeff x : ℝ) * ∏ a, f a (x a) := by
  classical
  simp_rw [Finset.sum_filter, Matrix.det_apply, coeff, Int.cast_sum, Finset.sum_mul]
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  symm
  apply Fintype.sum_equiv (σ.arrowCongr (Equiv.refl α))
  intro x
  have hid : ((σ.arrowCongr (Equiv.refl α)) x ∘ σ) = x := by ext i; simp
  rw [hid]
  by_cases hx : ordered x = true
  · simp only [hx, if_true, Units.smul_def, zsmul_eq_mul]
    congr 1
    apply Fintype.prod_equiv σ
    intro i
    simp
  · simp [hx]

private def tupleEquiv (α : Type*) : (α × α × α × α) ≃ (Fin 4 → α) where
  toFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  invFun f := (f 0,f 1,f 2,f 3)
  left_inv p := by rfl
  right_inv f := by ext i; fin_cases i <;> rfl

theorem sum_four {α : Type*} [Fintype α] (F : (Fin 4 → α) → ℝ) :
    ∑ x : Fin 4 → α, F x = ∑ a, ∑ b, ∑ c, ∑ d, F ![a,b,c,d] := by
  rw [← (tupleEquiv α).sum_comp F]
  simp only [Fintype.sum_prod_type]
  rfl
end Hardinian.Four

namespace Hardinian.Four
open Finset
private noncomputable def pair {α : Type*} [Fintype α] [LinearOrder α] (f h : α → ℝ) : ℝ :=
  ∑ a, ∑ b, (sgn a b : ℝ) * (f a * h b)

private theorem paired {α : Type*} [Fintype α] [LinearOrder α] (f : Fin 4 → α → ℝ) :
    (∑ x : Fin 4 → α, ((sgn (x 0) (x 1) : ℝ) * sgn (x 2) (x 3)) * ∏ a, f a (x a)) =
    pair (f 0) (f 1) * pair (f 2) (f 3) := by
  rw [sum_four]
  rw [mul_comm (pair (f 0) (f 1))]
  simp only [pair, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  simp [Fin.prod_univ_succ]
  ring

private theorem contracted {α : Type*} [Fintype α] [LinearOrder α] (f : Fin 4 → α → ℝ)
    (σ : Equiv.Perm (Fin 4)) :
    (∑ x : Fin 4 → α, ((sgn (x (σ 0)) (x (σ 1)) : ℝ) * sgn (x (σ 2)) (x (σ 3))) *
       ∏ a, f a (x a)) = pair (f (σ 0)) (f (σ 1)) * pair (f (σ 2)) (f (σ 3)) := by
  rw [← paired (fun i => f (σ i))]
  apply Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl α))
  intro x
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_symm, Equiv.refl_apply]
  rw [← Equiv.prod_comp σ (fun a => f a (x a))]

theorem pfaffian {α : Type*} [Fintype α] [LinearOrder α] (f : Fin 4 → α → ℝ) :
    (∑ i ∈ (univ : Finset (Fin 4 → α)).filter (fun i => ordered i),
      Matrix.det (Matrix.of fun a b : Fin 4 => f a (i b))) = pf (fun a b => pair (f a) (f b)) := by
  rw [reindex]
  simp_rw [coeff_eq, pf, Int.cast_add, Int.cast_sub, Int.cast_mul, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e1 := contracted f (Equiv.refl _)
  have e2 := contracted f (Equiv.swap (1 : Fin 4) 2)
  have e3 := contracted f ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.swap (1 : Fin 4) 2))
  simp [Equiv.swap_apply_def] at e1 e2 e3
  rw [e1,e2,e3]

end Hardinian.Four

namespace Hardinian.Four
open Finset

private noncomputable def expectB (n : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n+1), (n.choose i:ℝ) * F i

theorem expect_succ (n : ℕ) (F : ℕ → ℝ) :
    expectB (n+1) F = expectB n F + expectB n (fun i => F (i+1)) := by
  exact Finset.sum_choose_succ_mul (fun i _ => F i) n

theorem expect_add (u v : ℕ) (F : ℕ → ℝ) :
    expectB u (fun i => expectB v (fun j => F (i+j))) = expectB (u+v) F := by
  induction u generalizing F with
  | zero => simp [expectB]
  | succ u ih =>
    rw [expect_succ, Nat.succ_add, expect_succ, ih]
    congr 1
    simpa only [Nat.succ_add, Nat.succ_eq_add_one] using ih (fun s => F (s+1))

theorem expect_reflect (n : ℕ) (F : ℕ → ℝ) :
    expectB n F = expectB n (fun i => F (n-i)) := by
  unfold expectB
  rw [← sum_range_reflect (fun i => (n.choose i:ℝ) * F i)]
  apply sum_congr rfl
  intro i hi
  simp only [Nat.add_sub_cancel]
  rw [Nat.choose_symm (by simpa using mem_range.mp hi : i ≤ n)]

theorem counter_pair (u v : ℕ) :
    expectB u (fun i => expectB v (fun j => (sgn i j : ℝ))) =
      expectB (u+v) (fun s => (sgn u s : ℝ)) := by
  rw [expect_reflect u, ← expect_add]
  unfold expectB
  apply sum_congr rfl
  intro i hi
  obtain hi : i ≤ u := Nat.le_of_lt_succ (mem_range.mp hi)
  congr 1
  apply sum_congr rfl
  intro j _
  have h1 : u-i < j ↔ u < i+j := by omega
  have h2 : j < u-i ↔ i+j < u := by omega
  simp [sgn,h1,h2]

/-- The signed pair comparison for two different row lengths equals a single
central binomial interval. -/
theorem counter_interval (u v : ℕ) (huv : u ≤ v) :
    expectB u (fun i => expectB v (fun j => (sgn i j : ℝ))) =
      ∑ s ∈ Ioc u v, ((u+v).choose s : ℝ) := by
  rw [counter_pair]
  let p := u+v
  have his (s : ℕ) : (sgn u s : ℝ) =
      (if u < s then (1:ℝ) else 0) - (if s < u then 1 else 0) := by
    rcases lt_trichotomy u s with h|h|h
    · simp [sgn,h,not_lt_of_gt h]
    · simp [sgn,h]
    · simp [sgn,h,not_lt_of_gt h]
  simp_rw [his,expectB,mul_sub,Finset.sum_sub_distrib]
  have ref := expect_reflect p (fun s => if s < u then (1:ℝ) else 0)
  change _ = _ at ref
  unfold expectB at ref
  rw [ref]
  rw [← sum_sub_distrib]
  have eq1 : ∀ s ∈ range (p+1), p-s < u ↔ v < s := by
    intro s hs
    have hle : s ≤ p := Nat.le_of_lt_succ (mem_range.mp hs)
    dsimp [p] at *
    omega
  have eq2 : Ioc u v = (range (p+1)).filter (fun s => u < s ∧ s ≤ v) := by
    ext s
    simp [p]
    omega
  rw [eq2, sum_filter]
  apply sum_congr rfl
  intro s hs
  change _ - ((p.choose s:ℝ) * if p-s < u then 1 else 0) = _
  simp only [eq1 s hs]
  by_cases h : u < s <;> by_cases k : v < s <;> simp [p,h,k,show (s ≤ v) ↔ ¬ v < s by omega]
  omega

end Hardinian.Four

namespace Hardinian.Four
open Finset

private theorem weighted_fin (k N : ℕ) (hk : k ≤ N) (F : ℕ → ℝ) :
    ∑ i : Fin (N+1), binomialMass k i.val * F i.val = expectB k F / 2^k := by
  rw [Fin.sum_univ_eq_sum_range (fun i => binomialMass k i * F i)]
  rw [← Finset.sum_subset (f := fun i => binomialMass k i * F i)
       (range_mono (show k+1 ≤ N+1 by omega)) (by
         intro i _ hi
         simp only [mem_range, not_lt] at hi
         simp [binomialMass,Nat.choose_eq_zero_of_lt (show k < i by omega)])]
  unfold expectB
  rw [Finset.sum_div]
  exact sum_congr rfl (fun i _ => by unfold binomialMass; ring)

private noncomputable def interval (u v : ℕ) : ℝ :=
  (∑ s ∈ Ioc u v, ((u+v).choose s:ℝ)) / 2^(u+v)

theorem pair_binomial (u v N : ℕ) (huv : u ≤ v) (hv : v ≤ N) :
    pair (fun i : Fin (N+1) => binomialMass u i.val)
      (fun i : Fin (N+1) => binomialMass v i.val) = interval u v := by
  unfold pair
  have hs (a b : Fin (N+1)) : sgn a b = sgn a.val b.val := by rfl
  simp_rw [hs]
  calc
    _ = ∑ a : Fin (N+1), binomialMass u a.val *
        (∑ b : Fin (N+1), binomialMass v b.val * (sgn a.val b.val : ℝ)) := by
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      exact sum_congr rfl (fun b _ => by ring)
    _ = ∑ a : Fin (N+1), (binomialMass u a.val *
        expectB v (fun j => (sgn a.val j : ℝ))) / 2^v := by
      apply sum_congr rfl
      intro a _
      rw [weighted_fin v N hv (fun j => (sgn a.val j : ℝ))]
      ring
    _ = _ := by
      rw [← Finset.sum_div, weighted_fin u N (huv.trans hv) (fun i => expectB v (fun j => (sgn i j:ℝ))), counter_interval u v huv]
      simp [interval,pow_add,div_div]

theorem exact_minor {N : ℕ} (g : Gaps) (hg : deficits g 0 ≤ N) :
    minorMass N g = pf (fun a b => interval (N-deficits g a) (N-deficits g b)) := by
  classical
  unfold minorMass
  rw [if_pos hg]
  have ho : (univ : Finset (Fin 4 → Fin (N+1))).filter StrictMono =
      univ.filter (fun i => ordered i) := by ext i; simp [ordered_iff]
  rw [ho]
  change (∑ i ∈ (univ : Finset (Fin 4 → Fin (N+1))).filter (fun i => ordered i),
      Matrix.det (Matrix.of fun a b : Fin 4 => binomialMass (N-deficits g a) (i b).val)) = _
  rw [pfaffian (fun a (i : Fin (N+1)) => binomialMass (N-deficits g a) i.val)]
  unfold pf
  dsimp only
  have hp (a b : Fin 4) (hb : deficits g b ≤ deficits g a) :=
    pair_binomial (N-deficits g a) (N-deficits g b) N (Nat.sub_le_sub_left hb N) (Nat.sub_le _ _)
  rw [hp 0 1 (by simp [deficits]; omega), hp 2 3 (by simp [deficits]; omega),
      hp 0 2 (by simp [deficits]; omega), hp 1 3 (by simp [deficits]; omega),
      hp 0 3 (by simp [deficits]; omega), hp 1 2 (by simp [deficits]; omega)]

end Hardinian.Four

namespace Hardinian.Four
open Filter Topology

private noncomputable def center (n : ℕ) := binomialMass (2*n) n

theorem mass_factorial (p q : ℕ) :
    binomialMass (p+q) p = ((p+q).factorial:ℝ) /
      ((p.factorial:ℝ)*q.factorial * 2^(p+q)) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show p ≤ p+q by omega)
  rw [show p+q-p=q by omega] at h
  have eq : (((p+q).choose p : ℕ):ℝ)*p.factorial*q.factorial = (p+q).factorial := by
    exact_mod_cast h
  unfold binomialMass
  rw [← eq]
  field_simp

theorem center_eq (n : ℕ) :
    center n = ((2*n).factorial:ℝ) / ((n.factorial:ℝ)^2 * 2^(2*n)) := by
  unfold center
  rw [two_mul, mass_factorial]
  ring

theorem wallis_center : Tendsto (fun n : ℕ => (n:ℝ) * center n ^ 2) atTop (𝓝 (1/Real.pi)) := by
  have h := Stirling.tendsto_self_div_two_mul_self_add_one.div Real.Wallis.tendsto_W_nhds_pi_div_two
    (show Real.pi/2 ≠ 0 by positivity)
  have hv : (1/2:ℝ)/(Real.pi/2) = 1/Real.pi := by ring
  rw [hv] at h
  apply h.congr
  intro n
  change ((n:ℝ)/(2*n+1)) / Real.Wallis.W n = _
  rw [center_eq, Real.Wallis.W_eq_factorial_ratio, show 4*n = (2*n)*2 by omega, pow_mul]
  field_simp
end Hardinian.Four

namespace Hardinian.Jets
open Filter Topology

/-- A Taylor expansion through degree two, with a locally continuous remainder. -/
private def Jet (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∃ h : ℝ → ℝ, ContinuousAt h 0 ∧
    ∀ᶠ x in 𝓝 (0:ℝ), f x = a+b*x+c*x^2+h x*x^3

theorem constant (a : ℝ) : Jet (fun _ => a) a 0 0 := by
  refine ⟨fun _ => 0, continuousAt_const, ?_⟩
  filter_upwards with x
  ring

theorem linear (a b : ℝ) : Jet (fun x => a+b*x) a b 0 := by
  refine ⟨fun _ => 0, continuousAt_const, ?_⟩
  filter_upwards with x
  ring

theorem add {f g a b c d e v} (hf : Jet f a b c) (hg : Jet g d e v) :
    Jet (fun x => f x+g x) (a+d) (b+e) (c+v) := by
  obtain ⟨h,hh,eh⟩ := hf
  obtain ⟨k,hk,ek⟩ := hg
  refine ⟨fun x => h x+k x, hh.add hk, ?_⟩
  filter_upwards [eh,ek] with x hx hy
  rw [hx,hy]
  ring

theorem sub {f g a b c d e v} (hf : Jet f a b c) (hg : Jet g d e v) :
    Jet (fun x => f x-g x) (a-d) (b-e) (c-v) := by
  obtain ⟨h,hh,eh⟩ := hf
  obtain ⟨k,hk,ek⟩ := hg
  refine ⟨fun x => h x-k x, hh.sub hk, ?_⟩
  filter_upwards [eh,ek] with x hx hy
  rw [hx,hy]
  ring

theorem mul {f g a b c d e v} (hf : Jet f a b c) (hg : Jet g d e v) :
    Jet (fun x => f x*g x) (a*d) (b*d+a*e) (c*d+b*e+a*v) := by
  obtain ⟨h,hh,eh⟩ := hf
  obtain ⟨k,hk,ek⟩ := hg
  refine ⟨fun x => b*v+c*e+c*v*x+
    h x*(d+e*x+v*x^2)+k x*(a+b*x+c*x^2)+h x*k x*x^3, ?_, ?_⟩
  · fun_prop
  · filter_upwards [eh,ek] with x hx hy
    rw [hx,hy]
    ring

theorem inv_lin (b : ℝ) : Jet (fun x => (1+b*x)⁻¹) 1 (-b) (b^2) := by
  refine ⟨fun x => -b^3 / (1+b*x), ?_, ?_⟩
  · fun_prop (disch := simp)
  · have h : ContinuousAt (fun x : ℝ => 1+b*x) 0 := by fun_prop
    filter_upwards [h.eventually_ne (show (1+b*(0:ℝ)) ≠ 0 by simp)] with x hx
    field_simp
    ring

theorem scale_limit {f c} (h : Jet f 0 0 c) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * f ((n:ℝ)⁻¹)) atTop (𝓝 c) := by
  obtain ⟨r,hr,e⟩ := h
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl := (hr.tendsto.comp hi).mul hi
  rw [mul_zero] at hl
  have hv := tendsto_const_nhds (x := c) |>.add hl
  rw [add_zero] at hv
  apply hv.congr'
  filter_upwards [hi.eventually e,eventually_ge_atTop 1] with n hn hpos
  dsimp only [Function.comp_apply,Pi.add_apply,Pi.mul_apply]
  rw [hn]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp
  ring
end Hardinian.Jets

namespace Hardinian.Four
open Hardinian.Jets

private noncomputable def rise (a b : ℕ) (x : ℝ) := (1+((a:ℝ)+b+1)/2*x) * (1+((a:ℝ)+1)*x)⁻¹
private noncomputable def side : ℕ → ℝ → ℝ
  | 0,_ => 1
  | b+1,x => side b x * rise b 0 x
private noncomputable def shift : ℕ → ℕ → ℝ → ℝ
  | 0,b,x => side b x
  | a+1,b,x => shift a b x * rise a b x

private noncomputable def p1 (a b : ℝ) := -((a-b)^2 + a+b)/4
private noncomputable def sqsum (z : ℝ) := z*(z+1)*(2*z+1)/6
private noncomputable def p2 (a b : ℝ) := p1 a b ^ 2 / 2 - sqsum (a+b)/8 + (sqsum a+sqsum b)/2

private theorem step_jet (a b : ℕ) (f : ℝ → ℝ) (h : Jet f 1 (p1 a b) (p2 a b)) :
    Jet (fun x => f x * rise a b x) 1 (p1 ((a:ℝ)+1) b) (p2 ((a:ℝ)+1) b) := by
  have r := Jets.mul (linear 1 (((a:ℝ)+b+1)/2)) (inv_lin ((a:ℝ)+1))
  have q := Jets.mul h r
  convert q using 1 <;> first | rfl | (simp [p2,p1,sqsum]; ring) | ring

private theorem side_jet (b : ℕ) : Jet (side b) 1 (p1 b 0) (p2 b 0) := by
  induction b with
  | zero => simpa [side,p1,p2,sqsum] using (constant (1:ℝ))
  | succ b ih => simpa only [Nat.cast_succ,Nat.cast_zero, side] using step_jet b 0 (side b) (by simpa using ih)

theorem shift_jet (a b : ℕ) : Jet (shift a b) 1 (p1 a b) (p2 a b) := by
  induction a with
  | zero =>
    convert side_jet b using 1 <;> simp [shift,p1,p2,sqsum]
  | succ a ih => simpa only [Nat.cast_succ,shift] using step_jet a b (shift a b) ih

private theorem mass_step (t a b : ℕ) (ht : 0 < t) :
    binomialMass ((t+(a+1))+(t+b)) (t+(a+1)) =
      binomialMass ((t+a)+(t+b)) (t+a) * rise a b (t:ℝ)⁻¹ := by
  rw [mass_factorial, mass_factorial]
  rw [show t+(a+1)+(t+b) = (t+a+(t+b))+1 by omega,
    show t+(a+1) = (t+a)+1 by omega]
  simp only [Nat.factorial_succ, pow_succ, Nat.cast_add, Nat.cast_mul,Nat.cast_one,rise]
  have hn : (t:ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem side_eq (t b : ℕ) (ht : 0 < t) :
    binomialMass ((t+b)+t) (t+b) = center t * side b (t:ℝ)⁻¹ := by
  induction b with
  | zero => simp [side,center,two_mul]
  | succ b ih =>
    simpa [side,←mul_assoc,←ih] using mass_step t b 0 ht

theorem shift_eq (t a b : ℕ) (ht : 0 < t) :
    binomialMass ((t+a)+(t+b)) (t+a) = center t * shift a b (t:ℝ)⁻¹ := by
  induction a with
  | zero =>
    simp only [Nat.add_zero,shift]
    rw [Nat.add_comm t (t+b)]
    have he : binomialMass (t+b+t) t = binomialMass (t+b+t) (t+b) := by
      unfold binomialMass
      rw [Nat.choose_symm_of_eq_add (show t+b+t = t+(t+b) by omega)]
    rw [he, side_eq t b ht]
  | succ a ih =>
    rw [mass_step t a b ht, ih]
    simp [shift,mul_assoc]
end Hardinian.Four

namespace Hardinian.Four
open Hardinian.Jets Finset Filter Topology

private noncomputable def kernel (a b : ℕ) (x : ℝ) := ∑ j ∈ Ioc a b, shift j (a+b-j) x

theorem kernel_eq (a b t : ℕ) (ht : 0 < t) :
    interval (t+a) (t+b) = center t * kernel a b (t:ℝ)⁻¹ := by
  unfold interval kernel
  rw [Finset.sum_div,mul_sum]
  symm
  refine sum_nbij' (·+t) (·-t) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [mem_Ioc] at *; omega
  · intro x hx; simp only [mem_Ioc] at *; omega
  · intro x _; omega
  · intro x hx; simp only [mem_Ioc] at hx; omega
  · intro j hj
    simp only [mem_Ioc] at hj
    rw [← shift_eq t j (a+b-j) ht]
    change binomialMass _ _ = binomialMass _ _
    congr 1 <;> omega

private theorem jet_sum {s : Finset ℕ} {F : ℕ → ℝ → ℝ} {A B : ℕ → ℝ}
    (h : ∀ j ∈ s, Jet (F j) 1 (A j) (B j)) :
    Jet (fun x => ∑ j ∈ s, F j x) s.card (∑ j ∈ s, A j) (∑ j ∈ s, B j) := by
  induction s using Finset.induction_on with
  | empty => simpa using constant (0:ℝ)
  | @insert j s hj ih =>
    have E := Jets.add (h j (by simp)) (ih (fun k hk => h k (by simp [hk])))
    simpa [Finset.sum_insert hj,Finset.card_insert_of_notMem hj,add_comm (1:ℝ)]
      using E

private theorem antidif (P : ℕ → ℝ) (a b : ℕ) (h : a ≤ b) :
    ∑ j ∈ Ioc a b, (P j-P (j-1)) = P b-P a := by
  induction b,h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have he : Ioc a (b+1) = insert (b+1) (Ioc a b) := by ext j; simp only [mem_Ioc, mem_insert]; omega
    rw [he, Finset.sum_insert (by simp), ih]
    simp

private noncomputable def firstPrim (h j : ℝ) : ℝ :=
  -j*(3*h^2-6*h*j-3*h+4*j^2+6*j+2)/12
private noncomputable def secondPrim (h j : ℝ) : ℝ :=
  j*(15*h^4-60*h^3*j+30*h^3+120*h^2*j^2-15*h^2-120*h*j^3-120*h*j^2-60*h*j-30*h+
    48*j^4+120*j^3+160*j^2+120*j+32)/480
private noncomputable def K1 (a b : ℝ) := firstPrim (a+b) b-firstPrim (a+b) a
private noncomputable def K2 (a b : ℝ) := secondPrim (a+b) b-secondPrim (a+b) a

theorem kernel_jet (a b : ℕ) (hab : a ≤ b) :
    Jet (kernel a b) ((b:ℝ)-a) (K1 a b) (K2 a b) := by
  have h := jet_sum (s := Ioc a b) (F := fun j => shift j (a+b-j))
    (A := fun j => p1 j (a+b-j:ℕ)) (B := fun j => p2 j (a+b-j:ℕ))
    (fun j _ => shift_jet j (a+b-j))
  have h1 (j : ℕ) (hj : j ∈ Ioc a b) :
      p1 j (a+b-j:ℕ) = firstPrim (a+b) j - firstPrim (a+b) (j-1:ℕ) := by
    obtain ⟨hja,hjb⟩ := mem_Ioc.mp hj
    rw [Nat.cast_sub (by omega : j ≤ a+b),Nat.cast_sub (by omega : 1 ≤ j)]
    push_cast
    unfold firstPrim p1
    ring
  have h2 (j : ℕ) (hj : j ∈ Ioc a b) :
      p2 j (a+b-j:ℕ) = secondPrim (a+b) j - secondPrim (a+b) (j-1:ℕ) := by
    obtain ⟨hja,hjb⟩ := mem_Ioc.mp hj
    rw [Nat.cast_sub (by omega : j ≤ a+b),Nat.cast_sub (by omega : 1 ≤ j)]
    push_cast
    unfold secondPrim p2 p1 sqsum
    ring
  rw [sum_congr rfl h1, sum_congr rfl h2, antidif (fun j => firstPrim (a+b) j) a b hab,
    antidif (fun j => secondPrim (a+b) j) a b hab] at h
  change Jet (fun x => ∑ j ∈ Ioc a b, shift j (a+b-j) x) _ _ _
  simpa [K1,K2,Nat.cast_sub hab] using h

private noncomputable def scalePf (a b c d : ℕ) (x : ℝ) :=
  kernel a b x * kernel c d x - kernel a c x * kernel b d x + kernel a d x * kernel b c x

set_option maxHeartbeats 2500000 in
theorem pf_jet (a b c d : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    Jet (scalePf a b c d) 0 0
      (((b:ℝ)-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c)/24) := by
  have h := Jets.add (Jets.sub
    (Jets.mul (kernel_jet a b hab) (kernel_jet c d hcd))
    (Jets.mul (kernel_jet a c (hab.trans hbc)) (kernel_jet b d (hbc.trans hcd))))
    (Jets.mul (kernel_jet a d ((hab.trans hbc).trans hcd)) (kernel_jet b c hbc))
  convert h using 1 <;> first | rfl | (dsimp only [K1,K2,firstPrim,secondPrim]; ring) | ring


theorem k1_poly (a b : ℝ) : K1 a b = (a-b)*((a-b)^2+3*(a+b)+2)/12 := by
  unfold K1 firstPrim
  ring

theorem k1_sum (a b : ℕ) (hab : a ≤ b) :
    (∑ j ∈ Ioc a b, p1 j (a+b-j:ℕ)) = K1 a b := by
  have h1 (j : ℕ) (hj : j ∈ Ioc a b) :
      p1 j (a+b-j:ℕ) = firstPrim (a+b) j - firstPrim (a+b) (j-1:ℕ) := by
    obtain ⟨hja,hjb⟩ := mem_Ioc.mp hj
    rw [Nat.cast_sub (by omega : j ≤ a+b),Nat.cast_sub (by omega : 1 ≤ j)]
    push_cast
    unfold firstPrim p1
    ring
  rw [sum_congr rfl h1, antidif (fun j => firstPrim (a+b) j) a b hab]
  rfl

end Hardinian.Four

namespace Hardinian.Four
open Filter Topology

/-- The pointwise half of the registered four-row binomial-minor asymptotic. -/
theorem pointwise (g : Gaps) :
    Tendsto (fun n : ℕ => (n:ℝ)^3 * minorMass (n-2) g) atTop
      (𝓝 (gapDelta g / (24*Real.pi))) := by
  obtain ⟨x,y,z,w⟩ := g
  let g : Gaps := (x,y,z,w)
  let D := x+y+z+w+3
  let a := w+1
  let b := w+z+2
  let c := w+z+y+3
  have hjet := pf_jet 0 a b c (by omega) (by dsimp [a,b]; omega) (by dsimp [b,c]; omega)
  have hc : (((a:ℝ)-0)*(b-0)*(c-0)*(b-a)*(c-a)*(c-b)/24) = gapDelta g/24 := by
    dsimp [a,b,c,gapDelta,deltaG,g]
    push_cast
    ring
  have hj := Jets.scale_limit hjet
  rw [Nat.cast_zero, hc] at hj
  have hcombined := wallis_center.mul hj
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hr := (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := ((D+2:ℕ):ℝ))).mul hi)
  have hl := (hr.pow 3).mul hcombined
  convert (tendsto_add_atTop_iff_nat (D+2)).mp (hl.congr' ?_) using 1
  · simp; ring
  filter_upwards [eventually_ge_atTop 1] with t ht
  have tm : (t:ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  change (1+((D+2:ℕ):ℝ)*(t:ℝ)⁻¹)^3 *
    (((t:ℝ)*center t^2)*(t^2 * scalePf 0 a b c (t:ℝ)⁻¹)) =
      ((t+(D+2):ℕ):ℝ)^3 * minorMass (t+(D+2)-2) g
  rw [show t+(D+2)-2=t+D by omega, exact_minor g (by dsimp [D,g,deficits]; omega)]
  dsimp only [pf,scalePf]
  have h0 : t+D-deficits g 0=t+0 := by dsimp [D,g,deficits]; omega
  have h1 : t+D-deficits g 1=t+a := by dsimp [D,g,deficits,a]; omega
  have h2 : t+D-deficits g 2=t+b := by dsimp [D,g,deficits,b]; omega
  have h3 : t+D-deficits g 3=t+c := by dsimp [D,g,deficits,c]; omega
  rw [h0,h1,h2,h3]
  simp_rw [kernel_eq _ _ _ ht]
  push_cast
  field_simp

end Hardinian.Four

namespace Hardinian.Four

theorem center_pos (t : ℕ) : 0 < center t := by
  rw [center_eq]
  positivity

theorem binomial_nonneg (n i : ℕ) : 0 ≤ binomialMass n i := by unfold binomialMass; positivity

theorem binomial_le_center (t k j : ℕ) : binomialMass (2*t+k) j ≤ center t := by
  induction k generalizing j with
  | zero =>
    simp only [Nat.add_zero]
    unfold binomialMass center
    unfold binomialMass
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.choose_le_centralBinom j t
  | succ k ih =>
    change binomialMass ((2*t+k)+1) j ≤ _
    cases j with
    | zero =>
      calc
        binomialMass ((2*t+k)+1) 0 = binomialMass (2*t+k) 0 / 2 := by
          simp [binomialMass,pow_succ]; ring
        _ ≤ binomialMass (2*t+k) 0 := by linarith [binomial_nonneg (2*t+k) 0]
        _ ≤ _ := ih 0
    | succ j =>
      have eq : binomialMass ((2*t+k)+1) (j+1) =
          (binomialMass (2*t+k) j + binomialMass (2*t+k) (j+1))/2 := by
        unfold binomialMass
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        ring
      rw [eq]
      linarith [ih j,ih (j+1)]

theorem shift_abs_le_one (t a b : ℕ) (ht : 0 < t) : |shift a b (t:ℝ)⁻¹| ≤ 1 := by
  have he := shift_eq t a b ht
  have hm := binomial_le_center t (a+b) (t+a)
  rw [show 2*t+(a+b)=(t+a)+(t+b) by omega, he] at hm
  have hpos := center_pos t
  have hn := binomial_nonneg ((t+a)+(t+b)) (t+a)
  rw [he] at hn
  have h : 0 ≤ shift a b (t:ℝ)⁻¹ := nonneg_of_mul_nonneg_right hn hpos
  rw [abs_of_nonneg h]
  nlinarith
end Hardinian.Four

namespace Hardinian.Four

private def Estimates (t f p k h : ℝ) : Prop :=
  |t*(f-1)| ≤ k*h ∧ |t^2*(f-1)-t*p| ≤ k*(h^3+h^2)

private theorem propagate {t f r p s k h : ℝ} (h0 : Estimates t f p k h)
    (hf : |f| ≤ 1) (_hh : 0 ≤ h) (hk : k ≤ h)
    (hr : |t*(r-1)| ≤ h) (hr' : |t^2*(r-1)-t*s| ≤ h^2) :
    Estimates t (f*r) (p+s) (k+1) h := by
  obtain ⟨h1,h2⟩ := h0
  constructor
  · rw [show t*(f*r-1)=t*(f-1)+f*(t*(r-1)) by ring]
    calc
      _ ≤ |t*(f-1)| + |f| * |t*(r-1)| := by
        rw [← abs_mul]
        exact abs_add_le _ _
      _ ≤ k*h + 1*h := add_le_add h1 (mul_le_mul hf hr (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  · rw [show t^2*(f*r-1)-t*(p+s) = (t^2*(f-1)-t*p) + (t*(f-1))*(t*(r-1)) +
        (t^2*(r-1)-t*s) by ring]
    calc
      _ ≤ (|t^2*(f-1)-t*p| + |t*(f-1)| *|t*(r-1)|) + |t^2*(r-1)-t*s| := by
        grw [abs_add_le, abs_add_le]
        rw [abs_mul]
      _ ≤ (k*(h^3+h^2)+(k*h)*h)+h^2 := by
        exact add_le_add (add_le_add h2 (mul_le_mul h1 hr (abs_nonneg _)
          ((abs_nonneg _).trans h1))) hr'
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg h)]

private theorem stepr (t a b : ℕ) (ht : 0<t) (H : ℝ) (hH : (a:ℝ)+b+1 ≤ H) :
    let s := ((b:ℝ)-a-1)/2
    |(t:ℝ)*(rise a b (t:ℝ)⁻¹-1)| ≤ H ∧
      |(t:ℝ)^2*(rise a b (t:ℝ)⁻¹-1)-t*s| ≤ H^2 := by
  dsimp only
  let d : ℝ := a+1
  let s : ℝ := ((b:ℝ)-a-1)/2
  let T : ℝ := t
  have ht' : 0 < T := by dsimp [T]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have htd : 0 < T+d := by positivity
  have hT : |T/(T+d)| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact (div_le_one htd).mpr (by linarith)
  have hs : |s| ≤ H := by dsimp [s]; apply abs_le.mpr; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have hdH : |d| ≤ H := by rw [abs_of_pos hd]; dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) b]
  have h : rise a b T⁻¹ = 1+s/(T+d) := by
    unfold rise
    dsimp [s,d,T] at *
    field_simp
    ring
  constructor
  · change |T*(rise a b T⁻¹-1)| ≤ H
    rw [h, show T*(1+s/(T+d)-1) = s*(T/(T+d)) by ring, abs_mul]
    simpa using mul_le_mul hs hT (abs_nonneg _) ((abs_nonneg _).trans hs)
  · change |T^2*(rise a b T⁻¹-1)-T*s| ≤ H^2
    rw [h, show T^2*(1+s/(T+d)-1)-T*s = -(s*d)*(T/(T+d)) by field_simp; ring,
      abs_mul, abs_neg, abs_mul]
    have hH0 := (abs_nonneg _).trans hs
    simpa [pow_two] using mul_le_mul (mul_le_mul hs hdH (abs_nonneg _) hH0) hT (abs_nonneg _) (mul_nonneg hH0 hH0)

private theorem shift_step_est (t a b : ℕ) (H : ℝ) (ht : 0<t) (hh : (a:ℝ)+b+1 ≤ H)
    (h : Estimates t (shift a b (t:ℝ)⁻¹) (p1 a b) (a+b) H) :
    Estimates t (shift (a+1) b (t:ℝ)⁻¹) (p1 ((a:ℝ)+1) b) (a+b+1) H := by
  obtain ⟨h1,h2⟩ := stepr t a b ht H hh
  have p := propagate h (shift_abs_le_one t a b ht) (by linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b] : 0 ≤ H)
    (by linarith : (a:ℝ)+b ≤ H) h1 h2
  convert p using 1 <;> first | rfl | (unfold p1; ring)

private theorem side_shift_same (t a : ℕ) (ht : 0<t) : shift 0 a (t:ℝ)⁻¹ = shift a 0 (t:ℝ)⁻¹ := by
  apply mul_left_cancel₀ (center_pos t).ne'
  rw [←shift_eq t 0 a ht,←shift_eq t a 0 ht]
  simp only [Nat.add_zero]
  unfold binomialMass
  rw [Nat.add_comm t (t+a),Nat.choose_symm_of_eq_add (show t+a+t = t+(t+a) by omega)]

theorem scalar_bounds (t a b : ℕ) (H : ℝ) (ht : 0<t) (hh : (a:ℝ)+b+1 ≤ H) :
    |(t:ℝ)*(shift a b (t:ℝ)⁻¹-1)| ≤ (a+b:ℝ)*H ∧
    |(t:ℝ)^2*(shift a b (t:ℝ)⁻¹-1)-t*p1 a b| ≤ (a+b:ℝ)*(H^3+H^2) := by
  change Estimates _ _ _ _ _
  have base (u : ℕ) (hu : (u:ℝ)+1 ≤ H) :
      Estimates t (shift u 0 (t:ℝ)⁻¹) (p1 u 0) u H := by
    induction u with
    | zero => simp [Estimates,p1,shift,side]
    | succ u ih =>
      simpa using shift_step_est t u 0 H ht (by push_cast at hu; simp; linarith)
        (by simpa using ih (by push_cast at hu; linarith))
  induction a with
  | zero =>
    rw [side_shift_same _ _ ht]
    simpa [p1] using base b (by simpa using hh)
  | succ a ih =>
    have hh' : (a:ℝ)+b+1 ≤ H := by push_cast at hh; linarith
    simpa [add_assoc,add_comm,add_left_comm] using shift_step_est t a b H ht hh' (ih hh')

end Hardinian.Four

namespace Hardinian.Four
open Finset

private theorem abs_Ioc_le (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) (Z : ℝ)
    (h : ∀ j ∈ Ioc a b, |f j| ≤ Z) :
    |∑ j ∈ Ioc a b, f j| ≤ ((b:ℝ)-a)*Z := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa [nsmul_eq_mul,Nat.cast_sub hab] using
    (Ioc a b).sum_le_card_nsmul (fun j => |f j|) Z h

theorem kernel_bounds (t a b : ℕ) (ht : 0<t) (hab : a ≤ b) (H : ℝ)
    (hH : (a:ℝ)+b+1 ≤ H) :
    |(t:ℝ)*(kernel a b (t:ℝ)⁻¹-((b:ℝ)-a))| ≤ H^3 ∧
    |(t:ℝ)^2*(kernel a b (t:ℝ)⁻¹-((b:ℝ)-a)) - t*K1 a b| ≤ 2*H^5 := by
  let S := Ioc a b
  let F (j : ℕ) := shift j (a+b-j) (t:ℝ)⁻¹
  let p (j : ℕ) := p1 j (a+b-j:ℕ)
  have hv : (∑ _j ∈ S, (1:ℝ)) = (b:ℝ)-a := by simp [S,Nat.cast_sub hab]
  have hd : kernel a b (t:ℝ)⁻¹ - ((b:ℝ)-a) = ∑ j ∈ S, (F j-1) := by
    rw [sum_sub_distrib,hv]; rfl
  have h0 : 1 ≤ H := by linarith [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) b]
  have hl : (b:ℝ)-a ≤ H := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hbnd (j : ℕ) (hj : j ∈ S) :
      |(t:ℝ)*(F j-1)| ≤ H^2 ∧ |(t:ℝ)^2*(F j-1)-t*p j| ≤ 2*H^4 := by
    have Hjb := (mem_Ioc.mp hj).2
    have e : (j:ℝ)+(a+b-j:ℕ) = (a:ℝ)+b := by push_cast [Nat.cast_sub (by omega : j ≤ a+b)]; ring
    have bs := scalar_bounds t j (a+b-j) H ht (by rw [e]; exact hH)
    rw [e] at bs
    constructor
    · apply bs.1.trans
      calc
        _ ≤ H*H := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = _ := by ring
    · apply bs.2.trans
      calc
        _ ≤ H*(H^3+H^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (show 0≤H-1 by linarith) (show 0≤H^3 by positivity)]
  constructor
  · rw [hd,mul_sum]
    apply (abs_Ioc_le a b hab _ (H^2) (fun j hj => (hbnd j hj).1)).trans
    calc
      _ ≤ H*H^2 := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring
  · rw [hd,← k1_sum a b hab, mul_sum, mul_sum, ← sum_sub_distrib]
    apply (abs_Ioc_le a b hab _ (2*H^4) (fun j hj => (hbnd j hj).2)).trans
    calc
      _ ≤ H*(2*H^4) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring

end Hardinian.Four

namespace Hardinian.Four

private theorem product_error {t f g a b p q H : ℝ}
    (ha : |a| ≤ H) (hb : |b| ≤ H) (hH : 0 ≤ H)
    (e1 : |t*(f-a)| ≤ H^3) (e2 : |t*(g-b)| ≤ H^3)
    (e3 : |t^2*(f-a)-t*p| ≤ 2*H^5) (e4 : |t^2*(g-b)-t*q| ≤ 2*H^5) :
    |t^2*(f*g-a*b)-t*(a*q+b*p)| ≤ 5*H^6 := by
  have he : t^2*(f*g-a*b)-t*(a*q+b*p) =
      (t*(f-a))*(t*(g-b)) + a*(t^2*(g-b)-t*q) + b*(t^2*(f-a)-t*p) := by ring
  rw [he]
  calc
    _ ≤ (|t*(f-a)| * |t*(g-b)| + |a| * |t^2*(g-b)-t*q|) + |b| * |t^2*(f-a)-t*p| := by
      grw [abs_add_le, abs_add_le]
      simp only [abs_mul, le_refl]
    _ ≤ (H^3*H^3 + H*(2*H^5)) + H*(2*H^5) := by
      exact add_le_add (add_le_add
        (mul_le_mul e1 e2 (abs_nonneg _) (by positivity))
        (mul_le_mul ha e4 (abs_nonneg _) hH))
        (mul_le_mul hb e3 (abs_nonneg _) hH)
    _ = _ := by ring

theorem scalePf_bound (t a b c d : ℕ) (ht : 0<t) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (H : ℝ) (hH : 2*(d:ℝ)+1 ≤ H) :
    |(t:ℝ)^2 * scalePf a b c d (t:ℝ)⁻¹| ≤ 15 * H^6 := by
  let K (i j : ℕ) := kernel i j (t:ℝ)⁻¹
  let E (i j k l : ℕ) := (t:ℝ)^2*(K i j*K k l - ((j:ℝ)-i)*(l-k)) -
      t*(((j:ℝ)-i)*K1 k l + ((l:ℝ)-k)*K1 i j)
  have bound (i j k l : ℕ) (hij : i ≤ j) (hkl : k ≤ l) (hjd : j ≤ d) (hld : l ≤ d) :
      |E i j k l| ≤ 5*H^6 := by
    have hi : (i:ℝ) ≤ j := by exact_mod_cast hij
    have hk : (k:ℝ) ≤ l := by exact_mod_cast hkl
    have hj : (j:ℝ) ≤ d := by exact_mod_cast hjd
    have hl : (l:ℝ) ≤ d := by exact_mod_cast hld
    have f := kernel_bounds t i j ht hij H (by linarith)
    have g := kernel_bounds t k l ht hkl H (by linarith)
    apply product_error _ _ (by linarith [Nat.cast_nonneg (α:=ℝ) d]) f.1 g.1 f.2 g.2
    · rw [abs_of_nonneg (by linarith)]; linarith [Nat.cast_nonneg (α:=ℝ) i]
    · rw [abs_of_nonneg (by linarith)]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have decomp : (t:ℝ)^2 * scalePf a b c d (t:ℝ)⁻¹ = E a b c d - E a c b d + E a d b c := by
    dsimp [E,K,scalePf]
    simp only [k1_poly]
    ring
  rw [decomp]
  calc
    _ ≤ (|E a b c d| + |E a c b d|) + |E a d b c| := by
      have h : |E a b c d - E a c b d| ≤ |E a b c d| + |E a c b d| := by simpa [sub_eq_add_neg] using abs_add_le (E a b c d) (-E a c b d)
      exact (abs_add_le _ _).trans (add_le_add_left h _)
    _ ≤ (5*H^6+5*H^6)+5*H^6 :=
      add_le_add (add_le_add (bound a b c d hab hcd (hbc.trans hcd) le_rfl)
        (bound a c b d (hab.trans hbc) (hbc.trans hcd) hcd le_rfl))
        (bound a d b c ((hab.trans hbc).trans hcd) hbc le_rfl hcd)
    _ = _ := by ring
end Hardinian.Four

namespace Hardinian.Four

private theorem abs_interval (u v : ℕ) : |interval u v| ≤ 1 := by
  unfold interval
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  exact_mod_cast (show ∑ s ∈ Finset.Ioc u v, (u+v).choose s ≤ 2^(u+v) by
    rw [← Nat.sum_range_choose]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_Ioc] at hi
      simp only [Finset.mem_range]
      omega
    · intros; positivity)

private theorem minor_bounded (N : ℕ) (g : Gaps) : |minorMass N g| ≤ 3 := by
  by_cases hg : deficits g 0 ≤ N
  · rw [exact_minor g hg]
    let A (i j : Fin 4) := interval (N-deficits g i) (N-deficits g j)
    change |A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2| ≤ 3
    have h (i j k l : Fin 4) : |A i j * A k l| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul (abs_interval (N-deficits g i) (N-deficits g j))
        (abs_interval (N-deficits g k) (N-deficits g l)) (abs_nonneg _) zero_le_one
    linarith [abs_add_le (A 0 1 * A 2 3 - A 0 2 * A 1 3) (A 0 3 * A 1 2),
      abs_sub (A 0 1 * A 2 3) (A 0 2 * A 1 3), h 0 1 2 3, h 0 2 1 3, h 0 3 1 2]
  · simp [minorMass, hg]

private theorem rebase (x y z w t : ℕ) (ht : 0<t) :
    minorMass (t+(x+y+z+w+3)) (x,y,z,w) =
      center t ^ 2 * scalePf 0 (w+1) (w+z+2) (w+z+y+3) (t:ℝ)⁻¹ := by
  let D := x+y+z+w+3
  let g : Gaps := (x,y,z,w)
  change minorMass (t+D) g = _
  rw [exact_minor g (by dsimp [D,g,deficits]; omega)]
  dsimp only [pf,scalePf]
  have h0 : t+D-deficits g 0=t+0 := by dsimp [D,g,deficits]; omega
  have h1 : t+D-deficits g 1=t+(w+1) := by dsimp [D,g,deficits]; omega
  have h2 : t+D-deficits g 2=t+(w+z+2) := by dsimp [D,g,deficits]; omega
  have h3 : t+D-deficits g 3=t+(w+z+y+3) := by dsimp [D,g,deficits]; omega
  rw [h0,h1,h2,h3]
  simp_rw [kernel_eq _ _ _ ht]
  ring

set_option maxHeartbeats 500000 in
theorem uniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 6 ≤ n → ∀ g : Gaps,
    |(n:ℝ)^3 * minorMass (n-2) g| ≤ C*height g := by
  obtain ⟨L,hL⟩ := wallis_center.bddAbove_range
  have hbound (t : ℕ) : (t:ℝ)*center t ^ 2 ≤ L := hL (Set.mem_range_self t)
  have hL0 : 0 ≤ L := by simpa using hbound 0
  refine ⟨10^10*(L+1), by positivity, ?_⟩
  intro n hn g
  obtain ⟨x,y,z,w⟩ := g
  let D := x+y+z+w+3
  let P := ((x:ℝ)+1)*(y+1)*(z+1)*(w+1)
  have hp : (x+y+z+w+1:ℕ) ≤ (x+1)*(y+1)*(z+1)*(w+1) := by
    ring_nf
    omega
  have hpr : (x:ℝ)+y+z+w+1 ≤ P := by dsimp [P]; exact_mod_cast hp
  have hP : 1 ≤ P := by
    linarith only [hpr,Nat.cast_nonneg (α:=ℝ) x,Nat.cast_nonneg (α:=ℝ) y,
      Nat.cast_nonneg (α:=ℝ) z,Nat.cast_nonneg (α:=ℝ) w]
  have hheight : height (x,y,z,w) = P^16 := by simp [P,height,mul_pow]
  rw [hheight]
  by_cases hs : n ≤ 2*(D+2)
  · have hn' : (n:ℝ) ≤ 10*P := by
      dsimp [D] at hs
      have h : (n:ℝ) ≤ 2*((x:ℝ)+y+z+w+3+2) := by exact_mod_cast hs
      linarith only [h,hpr,hP]
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ)^3 by positivity)]
    calc
      _ ≤ (10*P)^3 * 3 := mul_le_mul (by gcongr) (minor_bounded _ _) (abs_nonneg _) (by positivity)
      _ = 3000*P^3 := by generalize P = a; ring
      _ ≤ (10^10*(L+1))*P^16 :=
        mul_le_mul (by linarith only [hL0]) (pow_le_pow_right₀ hP (by decide)) (by positivity) (by positivity)
  · let t := n-2-D
    have ht : 0<t := by dsimp [t]; omega
    have hnt : n-2=t+D := by dsimp [t]; omega
    have hn2 : (n:ℝ) ≤ 2*t := by exact_mod_cast (show n ≤ 2*t by dsimp [t]; omega)
    let F := scalePf 0 (w+1) (w+z+2) (w+z+y+3) (t:ℝ)⁻¹
    have hf : |(t:ℝ)^2*F| ≤ 15*(10*P)^6 := by
      apply scalePf_bound _ _ _ _ _ ht (by omega) (by omega) (by omega)
      push_cast
      linarith only [hpr,hP,Nat.cast_nonneg (α:=ℝ) x]
    rw [hnt, rebase _ _ _ _ _ ht]
    change |(n:ℝ)^3 * (center t^2 * F)| ≤ _
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ)^3 by positivity)]
    calc
      _ ≤ (2*(t:ℝ))^3 * |center t^2 * F| := by gcongr
      _ = 8 * ((t:ℝ)*center t^2) * |(t:ℝ)^2*F| := by
        simp only [abs_mul, abs_of_nonneg (sq_nonneg (center t)), abs_of_nonneg (sq_nonneg (t:ℝ))]
        generalize (t:ℝ) = u
        generalize center t = v
        generalize |F| = c
        ring
      _ ≤ (8*L)*(15*(10*P)^6) :=
        mul_le_mul (by linarith only [hbound t]) hf (abs_nonneg _) (by positivity)
      _ = (120000000*L)*P^6 := by generalize P = a; ring
      _ ≤ (10^10*(L+1))*P^16 :=
        mul_le_mul (by linarith only [hL0]) (pow_le_pow_right₀ hP (by decide)) (by positivity) (by positivity)
end Hardinian.Four

/-- The registered limit follows from the exact weighted array enumeration alone. -/
theorem Hardinian.limit_of_enumeration (h : OMA.R_oeis_a365468_R1.H1) :
    type_of% @OMA.S_oeis_a365468.main :=
  OMA.R_oeis_a365468_R1.main h ⟨Hardinian.Four.pointwise, Hardinian.Four.uniform⟩

#print axioms Hardinian.limit_of_enumeration
