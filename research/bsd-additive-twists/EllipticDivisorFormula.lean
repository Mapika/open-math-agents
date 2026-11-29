import AllDenominators

/-! # Integral divisor coefficients of sampled elliptic twists

The coefficient of a squarefree divisor d of g is a(g/d) times the product of
a(p²)−a(p)² over p dividing d. An actual elliptic Euler factor makes each
correction −p at good reduction and zero at bad reduction.
The resulting finite Dirichlet polynomial multiplies the original character twist.
The imported file contains the elliptic local recurrence and the earlier convergence
proof by carterleffen with ATLAS and Michael Stoll. -/

namespace RationalEuler
open Finset Submodule
noncomputable section

/-- Insert a coefficient at multiples of d and zero elsewhere. -/
def insertAt (d : ℕ) : (ℕ → ℤ) →ₗ[ℤ] (ℕ → ℤ) where
  toFun f n := if d ∣ n then f (n/d) else 0
  map_add' f g := by funext n; by_cases h : d ∣ n <;> simp [h]
  map_smul' k f := by funext n; by_cases h : d ∣ n <;> simp [h]

theorem insertAt_apply (d : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    insertAt d f n = if d ∣ n then f (n/d) else 0 := rfl

private theorem composite {p d : ℕ} (hp : 0 < p) (f : ℕ → ℤ) :
    insertAt p (insertAt d f) = insertAt (p*d) f := by
  funext n
  simp only [insertAt_apply]
  by_cases h : p∣n
  · obtain ⟨k,rfl⟩ := h
    simp [Nat.mul_div_cancel_left _ hp,Nat.mul_dvd_mul_iff_left hp,Nat.mul_div_mul_left _ _ hp]
  · have no : ¬p*d∣n := fun h' => h ((Nat.dvd_mul_right p d).trans h')
    simp [h,no]

def shifts (g : ℕ) (f : ℕ → ℤ) : Submodule ℤ (ℕ → ℤ) :=
  span ℤ ((fun d => insertAt d f) '' {d | d ∣ g ∧ Squarefree d})

private theorem basic_mem {d g : ℕ} (f : ℕ → ℤ) (h : d∣g) (sf : Squarefree d) :
    insertAt d f ∈ shifts g f := subset_span ⟨d,⟨h,sf⟩,rfl⟩

private theorem grows {e g : ℕ} (f : ℕ → ℤ) (h : e ∣ g) : shifts e f ≤ shifts g f := by
  apply span_le.mpr
  rintro _ ⟨d,⟨he,hs⟩,rfl⟩
  exact basic_mem f (he.trans h) hs

private theorem disjoint_shift {p e : ℕ} (hp : p.Prime) (hpe : ¬p ∣ e) (f : ℕ → ℤ)
    {u : ℕ → ℤ} (h : u ∈ shifts e f) : insertAt p u ∈ shifts (p*e) f := by
  have sub : shifts e f ≤ (shifts (p*e) f).comap (insertAt p) := by
    apply span_le.mpr
    rintro _ ⟨d,⟨hd,hs⟩,rfl⟩
    change insertAt p (insertAt d f) ∈ shifts (p*e) f
    rw [composite hp.pos]
    exact basic_mem f (Nat.mul_dvd_mul_left p hd) (Nat.squarefree_mul_iff.mpr
      ⟨hp.coprime_iff_not_dvd.mpr (fun h => hpe (h.trans hd)),hp.squarefree,hs⟩)
  exact sub h

private theorem dilation_mem (W : WeierstrassCurve ℚ) (g : ℕ) (hg : 0<g) :
    (fun n => W.LFunction (g*n)) ∈ shifts g W.LFunction := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_cases one : g=1
    · subst g
      have h := basic_mem (g:=1) W.LFunction (dvd_refl 1) squarefree_one
      have eq : insertAt 1 W.LFunction = (fun n => W.LFunction (1*n)) := by funext n; simp [insertAt_apply]
      rwa [eq] at h
    let p := g.minFac
    have hp : p.Prime := Nat.minFac_prime one
    let e := g/p
    have eq : p*e=g := Nat.mul_div_cancel' (Nat.minFac_dvd g)
    have ep : 0<e := Nat.div_pos (Nat.le_of_dvd hg (Nat.minFac_dvd g)) hp.pos
    have lt : e<g := Nat.div_lt_self hg hp.one_lt
    have eg : e∣g := eq ▸ Nat.dvd_mul_left e p
    obtain ⟨A,C,rec⟩ := integer_hecke W p hp
    have main := grows W.LFunction eg (ih e lt ep)
    by_cases hpe : p∣e
    · have ec : 0<e/p := Nat.div_pos (Nat.le_of_dvd ep hpe) hp.pos
      have ed : e/p ∣ e := Nat.div_dvd_of_dvd hpe
      have lower := grows W.LFunction (ed.trans eg) (ih (e/p) ((Nat.div_le_self ..).trans_lt lt) ec)
      convert (shifts g W.LFunction).sub_mem ((shifts g W.LFunction).smul_mem A main)
        ((shifts g W.LFunction).smul_mem C lower) using 1
      funext n
      have ar : e*n/p=(e/p)*n := by
        conv_lhs => rw [←Nat.mul_div_cancel' hpe,Nat.mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
      rw [←eq,Nat.mul_assoc,rec,if_pos (dvd_mul_of_dvd_left hpe n),ar]
      rfl
    · have lower := disjoint_shift hp hpe W.LFunction (ih e lt ep)
      rw [eq] at lower
      convert (shifts g W.LFunction).sub_mem ((shifts g W.LFunction).smul_mem A main)
        ((shifts g W.LFunction).smul_mem C lower) using 1
      funext n
      rw [←eq,Nat.mul_assoc,rec]
      change _ = A * W.LFunction (e*n) - C*insertAt p (fun k => W.LFunction (e*k)) n
      by_cases h : p∣n
      · obtain ⟨k,rfl⟩ := h
        rw [if_pos (dvd_mul_of_dvd_right (Nat.dvd_mul_right p k) e),insertAt_apply,if_pos (Nat.dvd_mul_right p k)]
        rw [show e*(p*k)=p*(e*k) by ac_rfl,Nat.mul_div_cancel_left _ hp.pos,Nat.mul_div_cancel_left _ hp.pos]
      · simp [insertAt_apply,h,show ¬p∣e*n from (fun v => (hp.dvd_mul.mp v).elim hpe h)]

theorem squarefree_divisor_expansion (W : WeierstrassCurve ℚ) (g : ℕ) (hg : 0 < g) :
    ∃ c : ℕ → ℤ, (∀ d : ℕ, ¬(d ∣ g ∧ Squarefree d) → c d=0) ∧
      ∀ n : ℕ, W.LFunction (g*n)= ∑ d ∈ g.divisors, if d∣n then c d*W.LFunction (n/d) else 0 := by
  classical
  let S := g.divisors.filter Squarefree
  have h := dilation_mem W g hg
  have hs : {d : ℕ | d∣g ∧ Squarefree d} = (↑S : Set ℕ) := by ext d; simp [S,hg.ne']
  rw [shifts,hs] at h
  obtain ⟨a,ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℤ).mp h
  let c (d : ℕ) := if d ∈ S then a d else 0
  refine ⟨c,fun d h => ?_,fun n => ?_⟩
  · simpa [c,S,hg.ne'] using (if_neg h : (if d∣g ∧ Squarefree d then a d else 0)=0)
  · have value := congrFun ha n
    rw [Finset.sum_apply] at value
    rw [←value]
    simp only [Pi.smul_apply,smul_eq_mul,insertAt_apply]
    rw [← Finset.sum_subset (show S⊆g.divisors from filter_subset ..) (fun d _ hd => by simp [c,hd])]
    apply sum_congr rfl
    intro d hd
    by_cases hn : d∣n <;> simp [c,hd,hn]
end
end RationalEuler

namespace RationalEuler
open Finset
noncomputable section

/-- On positive multiples, the diagonal coefficient is f(1)=1. Hence the values
at divisors of g alone identify every coefficient of a supported expansion. -/
theorem expansion_unique {f : ℕ → ℤ} (hf : f 1 = 1) {g : ℕ} (hg : 0 < g)
    {a b : ℕ → ℤ} (ha : ∀ d, ¬d ∣ g → a d=0) (hb : ∀ d, ¬d ∣ g → b d=0)
    (hs : ∀ n ∈ g.divisors,
       (∑ d ∈ g.divisors, if d∣n then a d*f (n/d) else 0) =
       (∑ d ∈ g.divisors, if d∣n then b d*f (n/d) else 0)) : a=b := by
  classical
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n∣g
    · have nn := Nat.pos_of_dvd_of_pos hn hg
      have mem := Nat.mem_divisors.mpr ⟨hn,hg.ne'⟩
      have he := hs n mem
      rw [←Finset.sum_erase_add _ _ mem,←Finset.sum_erase_add _ _ mem] at he
      have lead :
          (∑ d ∈ g.divisors.erase n, if d∣n then a d*f (n/d) else 0) =
          (∑ d ∈ g.divisors.erase n, if d∣n then b d*f (n/d) else 0) := by
        apply sum_congr rfl
        intro d hd
        by_cases hdn : d∣n
        · have small : d<n := lt_of_le_of_ne (Nat.le_of_dvd nn hdn) (Finset.mem_erase.mp hd).1
          rw [ih d small]
        · simp [hdn]
      simp only [dvd_refl,if_true,Nat.div_self nn,hf,mul_one] at he
      omega
    · rw [ha n hn,hb n hn]

theorem elliptic_divisor_expansion_unique (W : WeierstrassCurve ℚ) (g : ℕ) (hg : 0 < g) :
    ∃! c : ℕ → ℤ, (∀ d : ℕ, ¬(d ∣ g ∧ Squarefree d) → c d=0) ∧
      ∀ n : ℕ, W.LFunction (g*n)= ∑ d ∈ g.divisors, if d∣n then c d*W.LFunction (n/d) else 0 := by
  obtain ⟨a,ha⟩ := squarefree_divisor_expansion W g hg
  refine ⟨a,ha,fun b hb => ?_⟩
  exact expansion_unique (source_multiplicative W).map_one hg
    (fun d hd => hb.1 d (fun h => hd h.1)) (fun d hd => ha.1 d (fun h => hd h.1))
    (fun n _ => (hb.2 n).symm.trans (ha.2 n))
end
end RationalEuler

namespace RationalEuler
noncomputable section

/-- A prime-power dilation has only two terms, with their coefficients expressed
entirely in the original elliptic coefficients. At a linear or constant local
Euler factor the second coefficient vanishes. -/
theorem prime_power_dilation (W : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) (k n : ℕ) :
    W.LFunction (p^(k+1)*n) = W.LFunction (p^(k+1))*W.LFunction n +
      (W.LFunction (p^2) - W.LFunction p ^ 2) * W.LFunction (p^k) *
        (if p ∣ n then W.LFunction (n/p) else 0) := by
  obtain ⟨A,C,rec⟩ := integer_hecke W p hp
  have one := (source_multiplicative W).map_one
  have first : W.LFunction p=A := by
    simpa only [Nat.mul_one,one,if_neg hp.not_dvd_one,mul_one,mul_zero,sub_zero] using rec 1
  have second : W.LFunction (p^2)=A*A-C := by
    simpa only [pow_two,if_pos (dvd_refl p),Nat.div_self hp.pos,one,first,mul_one] using rec p
  let b := if p ∣ n then W.LFunction (n/p) else 0
  have step (l n : ℕ) :
      W.LFunction (p^(l+2)*n)=A*W.LFunction (p^(l+1)*n)-C*W.LFunction (p^l*n) := by
    have fac (j : ℕ) : p^(j+1)*n = p*(p^j*n) := by rw [pow_succ]; ac_rfl
    rw [fac (l+1),rec,if_pos (fac l ▸ Nat.dvd_mul_right p (p^l*n)),fac l,
      Nat.mul_div_cancel_left _ hp.pos]
  have localStep (l : ℕ) : W.LFunction (p^(l+2)) =
      A*W.LFunction (p^(l+1))-C*W.LFunction (p^l) := by simpa only [Nat.mul_one] using step l 1
  have res : ∀ j : ℕ, W.LFunction (p^(j+1)*n) =
      W.LFunction (p^(j+1))*W.LFunction n-C*W.LFunction (p^j)*b := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => simpa [b,one,first] using rec n
    | one =>
      rw [step 0 n, localStep 0]
      simp only [Nat.zero_add,pow_one,pow_zero,one_mul,one,first]
      rw [rec]
      dsimp [b]
      ring
    | more j hj hj1 =>
      rw [step (j+1) n,hj1,hj,localStep (j+1),localStep j]
      ring
  rw [res k,second,first]
  dsimp [b]; ring
end
end RationalEuler

namespace RationalEuler
open Finset
noncomputable section

def correction (W : WeierstrassCurve ℚ) (p : ℕ) : ℤ := W.LFunction (p^2)-W.LFunction p^2

def divisorTerm (W : WeierstrassCurve ℚ) (g : ℕ) (s : Finset ℕ) (n : ℕ) : ℤ :=
  (∏ p ∈ s, correction W p) * W.LFunction (g/(∏ p ∈ s,p)) *
    insertAt (∏ p ∈ s,p) W.LFunction n

private theorem split_terms (W : WeierstrassCurve ℚ) {p g : ℕ}
    (hp : p.Prime) (free : ¬p∣g) (k : ℕ) {s : Finset ℕ} (hs : s⊆g.primeFactors) (n : ℕ) :
    divisorTerm W (p^(k+1)*g) s n = W.LFunction (p^(k+1))*divisorTerm W g s n ∧
    divisorTerm W (p^(k+1)*g) (insert p s) n =
      correction W p*W.LFunction (p^k)*(if p∣n then divisorTerm W g s (n/p) else 0) := by
  let d:=∏ l ∈ s,l
  have hdiv : d∣g := (prod_dvd_prod_of_subset s g.primeFactors id hs).trans (Nat.prod_primeFactors_dvd g)
  have pn : p∉s := fun h => free (Nat.dvd_of_mem_primeFactors (hs h))
  have cop : p.Coprime (g/d) :=
    hp.coprime_iff_not_dvd.mpr (fun h => free (h.trans (Nat.div_dvd_of_dvd hdiv)))
  have fact (j : ℕ) : W.LFunction ((p^j*g)/d) = W.LFunction (p^j)*W.LFunction (g/d) := by
    rw [Nat.mul_div_assoc _ hdiv,(source_multiplicative W).map_mul_of_coprime (cop.pow_left j)]
  constructor
  · dsimp only [divisorTerm]
    change _ * W.LFunction ((p^(k+1)*g)/d)*_ = _
    rw [fact]; ring
  · simp only [divisorTerm,prod_insert pn]
    change (correction W p * _) * W.LFunction ((p^(k+1)*g)/(p*d)) * insertAt (p*d) W.LFunction n = _
    have div : (p^(k+1)*g)/(p*d)=(p^k*g)/d := by
      rw [pow_succ,show p^k*p*g=p*(p^k*g) by ac_rfl,Nat.mul_div_mul_left _ _ hp.pos]
    rw [div,fact]
    by_cases hn : p∣n
    · obtain ⟨m,rfl⟩ := hn
      simp only [Nat.dvd_mul_right,if_true,Nat.mul_div_cancel_left _ hp.pos,insertAt_apply,
        Nat.mul_dvd_mul_iff_left hp.pos,Nat.mul_div_mul_left _ _ hp.pos]
      ring
    · have hno : ¬p*d∣n := fun h => hn ((Nat.dvd_mul_right p d).trans h)
      simp [insertAt_apply,hn,hno]

/-- Explicit every-prime integral divisor expansion, without choosing any local constants. -/
theorem all_divisor_formula (W : WeierstrassCurve ℚ) (g : ℕ) (hg : 0 < g) (n : ℕ) :
    W.LFunction (g*n) = ∑ s ∈ g.primeFactors.powerset, divisorTerm W g s n := by
  induction g using Nat.recOnPrimePow generalizing n with
  | zero => omega
  | one => simp [divisorTerm,insertAt_apply,(source_multiplicative W).map_one]
  | prime_pow_mul g p a hp free ha ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have gp : 0<g := Nat.pos_of_mul_pos_left hg
    have pn : p ∉ g.primeFactors := fun h => free (Nat.dvd_of_mem_primeFactors h)
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) gp.ne',
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp,Finset.singleton_union,sum_powerset_insert pn]
    rw [Nat.mul_assoc,prime_power_dilation W p hp]
    change W.LFunction (p^(k+1))*W.LFunction (g*n) +
      correction W p*W.LFunction (p^k)*(if p∣g*n then W.LFunction (g*n/p) else 0) = _
    congr 1
    · rw [ih gp n,Finset.mul_sum]
      apply sum_congr rfl
      intro s hs
      exact (split_terms W hp free k (mem_powerset.mp hs) n).1.symm
    · by_cases hn : p∣n
      · obtain ⟨m,rfl⟩ := hn
        rw [if_pos (dvd_mul_of_dvd_right (Nat.dvd_mul_right p m) g),
          show g*(p*m)/p=g*m by rw [show g*(p*m)=p*(g*m) by ac_rfl,Nat.mul_div_cancel_left _ hp.pos],
          ih gp m,Finset.mul_sum]
        apply sum_congr rfl
        intro s hs
        simpa only [Nat.dvd_mul_right,if_true,Nat.mul_div_cancel_left _ hp.pos] using
          (split_terms W hp free k (mem_powerset.mp hs) (p*m)).2.symm
      · rw [if_neg (fun h => (hp.dvd_mul.mp h).elim free hn),mul_zero]
        symm
        apply sum_eq_zero
        intro s hs
        simp only [(split_terms W hp free k (mem_powerset.mp hs) n).2,if_neg hn,mul_zero]
end
end RationalEuler

namespace RationalEuler
open Finset
noncomputable section

/-- The unique coefficient, extended by zero away from squarefree divisors of g. -/
def divisorCoefficient (W : WeierstrassCurve ℚ) (g d : ℕ) : ℤ :=
  if d∣g ∧ Squarefree d then (∏ p ∈ d.primeFactors,correction W p)*W.LFunction (g/d) else 0

theorem explicit_divisor_expansion (W : WeierstrassCurve ℚ) (g : ℕ) (hg : 0<g) (n : ℕ) :
    W.LFunction (g*n) = ∑ d ∈ g.divisors,
      if d∣n then divisorCoefficient W g d * W.LFunction (n/d) else 0 := by
  classical
  let D (s : Finset ℕ) := ∏ p ∈ s,p
  let S := g.primeFactors.powerset
  let T := g.divisors.filter Squarefree
  have basic (s : Finset ℕ) (hs : s∈S) := Finset.mem_powerset.mp hs
  have prime (s : Finset ℕ) (hs : s∈S) : ∀ p∈s,p.Prime :=
    fun p h => Nat.prime_of_mem_primeFactors (basic s hs h)
  have factors (s : Finset ℕ) (hs : s∈S) : (D s).primeFactors=s :=
    Nat.primeFactors_prod (prime s hs)
  have incl (s : Finset ℕ) (hs : s∈S) : D s ∈ T := by
    have hd : D s ∣ g := (prod_dvd_prod_of_subset s g.primeFactors id (basic s hs)).trans (Nat.prod_primeFactors_dvd g)
    have sq : Squarefree (D s) := by
      apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro a ha b hb hab
        apply Nat.coprime_iff_isRelPrime.mp
        exact (Nat.coprime_primes (prime s hs a ha) (prime s hs b hb)).mpr hab
      · exact fun p hp => (prime s hs p hp).squarefree
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hg.ne'⟩,sq⟩
  have image : S.image D=T := by
    ext d
    constructor
    · rintro h
      obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      exact incl s hs
    · intro hd
      obtain ⟨hd,hs⟩ := mem_filter.mp hd
      exact mem_image.mpr ⟨d.primeFactors,mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hg.ne'),
        Nat.prod_primeFactors_of_squarefree hs⟩
  rw [←Finset.sum_subset (show T⊆g.divisors from filter_subset ..) (fun d hd hn => by
    have no : ¬Squarefree d := fun h => hn (mem_filter.mpr ⟨hd,h⟩)
    simp [divisorCoefficient,no])]
  rw [←image,Finset.sum_image (fun s hs t ht he =>
    (factors s hs).symm.trans ((congrArg Nat.primeFactors he).trans (factors t ht)))]
  rw [all_divisor_formula W g hg n]
  apply sum_congr rfl
  intro s hs
  obtain ⟨hd,sq⟩ := mem_filter.mp (incl s hs)
  have dvd := (Nat.mem_divisors.mp hd).1
  by_cases dn : D s ∣ n
  · simp only [divisorTerm,divisorCoefficient,if_pos dn,if_pos (And.intro dvd sq),factors s hs,insertAt_apply]
    change _ * (if D s∣n then _ else _) = _
    rw [if_pos dn]
  · change _*insertAt (D s) _ n = _
    simp [insertAt_apply,dn]

end
end RationalEuler

namespace RationalEuler
open WeierstrassCurve NumberField IsDedekindDomain Rat.HeightOneSpectrum
open Classical
noncomputable section

private theorem local_correction (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    (W.localPowerSeries R).coeff 2 - (W.localPowerSeries R).coeff 1 ^ 2 =
      if (W.minimal R).HasGoodReduction R then -(Nat.card (IsLocalRing.ResidueField R) : ℤ) else 0 := by
  let B : ℤ := if (W.minimal R).HasGoodReduction R then (Nat.card (IsLocalRing.ResidueField R) : ℤ) else 0
  obtain ⟨A,eq⟩ : ∃ A : ℤ, W.localPolynomial R =
      1-Polynomial.C A * Polynomial.X + Polynomial.C B * Polynomial.X^2 := by
    unfold localPolynomial
    split
    · rename_i h
      exact ⟨(Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 - (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ),by simp only [B,if_pos h]⟩
    · rename_i h
      simp only [B,if_neg h, map_zero,zero_mul,add_zero]
      split
      · exact ⟨1,by simp⟩
      · split
        · exact ⟨-1,by simp⟩
        · exact ⟨0,by simp⟩
  have hc : PowerSeries.constantCoeff (W.localPolynomial R : PowerSeries ℤ) = 1 := by rw [eq]; simp
  have inv := PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 hc
  change (W.localPolynomial R : PowerSeries ℤ)*W.localPowerSeries R=1 at inv
  rw [eq] at inv
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow] at inv
  obtain ⟨s1,ss⟩ := local_steps inv
  have z : (W.localPowerSeries R).coeff 0=1 := by simp [localPowerSeries]
  have s2 := ss 0
  simp only [z,Nat.zero_add,mul_one] at s1 s2
  rw [s2,s1]
  convert (show A*A-B-A^2 = -B by ring) using 1
  dsimp [B]; split <;> simp

/-- The local second-order correction is -p at good reduction and zero otherwise. -/
theorem correction_at_place (W : WeierstrassCurve ℚ) (v : Places) :
    correction W (natGenerator v) =
      if ((W.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
        (v.adicCompletionIntegers ℚ) then -(natGenerator v : ℤ) else 0 := by
  let p:=natGenerator v
  let R:=v.adicCompletionIntegers ℚ
  let V:=W.baseChange (v.adicCompletion ℚ)
  have eq (k : ℕ) : W.LFunction (p^k) = (V.localPowerSeries R).coeff k := source_coefficients W v k
  have one : W.LFunction p = (V.localPowerSeries R).coeff 1 := by simpa only [pow_one] using eq 1
  unfold correction
  rw [eq 2,one]
  have h := local_correction R V
  simpa only [R,V,card_prime] using h

end
end RationalEuler

namespace RationalEuler
open Finset RationalTwists
noncomputable section

def polynomialFactor {q : ℕ} (W : WeierstrassCurve ℚ) (g : ℕ)
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ d ∈ g.divisors, (divisorCoefficient W g d : ℂ) * χ (d : ZMod q) * (d:ℂ)^(-s)

/-- For every character and every positive g, dilation of the original elliptic
coefficients multiplies the twisted Dirichlet series by an explicit finite
Dirichlet polynomial on its half-plane of absolute convergence. -/
theorem sampled_dirichlet_polynomial {q : ℕ} (W : WeierstrassCurve ℚ) (g : ℕ)
    (hg : 0<g) (χ : DirichletCharacter ℂ q) (s : ℂ)
    (abs : LSeriesSummable (fun n => (W.LFunction n : ℂ)) s) :
    LSeries (fun n : ℕ => χ (n : ZMod q) * (W.LFunction (g*n) : ℂ)) s =
    polynomialFactor W g χ s * LSeries (fun n : ℕ => χ (n : ZMod q)*(W.LFunction n : ℂ)) s := by
  classical
  let u (n : ℕ) : ℂ := χ (n : ZMod q)*(W.LFunction n : ℂ)
  let A (d : ℕ) : ℂ := (divisorCoefficient W g d : ℂ)*χ (d : ZMod q)
  have lin : (fun n : ℕ => χ (n : ZMod q) * (W.LFunction (g*n) : ℂ)) =
      ∑ d ∈ g.divisors,A d • pad d u := by
    funext n
    rw [explicit_divisor_expansion W g hg n,Int.cast_sum,Finset.mul_sum,Finset.sum_apply]
    apply sum_congr rfl
    intro d hd
    by_cases hn : d∣n
    · obtain ⟨k,rfl⟩ := hn
      have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hg
      simp only [Pi.smul_apply,smul_eq_mul,RationalTwists.pad_multiple dp,if_pos (Nat.dvd_mul_right d k),
        Int.cast_mul,Nat.mul_div_cancel_left _ dp,Nat.cast_mul,map_mul,A,u]
      ring
    · simp [RationalTwists.pad,hn]
  have t : LSeriesSummable u s := χ.LSeriesSummable_mul abs
  rw [lin,LSeries_sum (fun d hd => ((summable_pad_iff (Nat.pos_of_dvd_of_pos
    (Nat.mem_divisors.mp hd).1 hg) u s).mpr t).smul (A d)),polynomialFactor,Finset.sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [LSeries_smul,lseries_pad (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hg)]
  change A d * ((d:ℂ)^(-s)*LSeries u s) = (A d*(d:ℂ)^(-s))*LSeries u s
  ring

/-- One bound works for the whole half-plane with nonnegative real part. -/
theorem polynomialFactor_bound {q : ℕ} (W : WeierstrassCurve ℚ) (g : ℕ) (hg : 0 < g)
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 0 ≤ s.re) :
    ‖polynomialFactor W g χ s‖ ≤ ∑ d ∈ g.divisors, ‖(divisorCoefficient W g d : ℂ)*χ (d : ZMod q)‖ := by
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro d hd
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_dilation_le_one
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hg) hs)

end
end RationalEuler

namespace RationalEuler

/-- Source elliptic L-series throughout the full known half-plane; absolute
convergence comes from the previously accepted proof #4069. -/
theorem source_sampled_dirichlet_polynomial {q : ℕ} (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (g : ℕ) (hg : 0 < g) (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 3/2 < s.re) :
    LSeries (fun n : ℕ => χ (n : ZMod q) * (W.LFunction (g*n) : ℂ)) s =
    polynomialFactor W g χ s * LSeries (fun n : ℕ => χ (n : ZMod q)*(W.LFunction n : ℂ)) s :=
  sampled_dirichlet_polynomial W g hg χ s (source_absolutely_convergent W s hs)

end RationalEuler

#print axioms RationalEuler.explicit_divisor_expansion
#print axioms RationalEuler.correction_at_place
#print axioms RationalEuler.elliptic_divisor_expansion_unique
#print axioms RationalEuler.source_sampled_dirichlet_polynomial
