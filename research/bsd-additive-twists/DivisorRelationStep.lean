import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-! Integral finite-divisor identity for the actual rational elliptic Euler product. -/

/-! The classical coefficient recurrence for the Euler factors of rational Weierstrass curves.
The proof uses Mathlib's actual local factors at every height-one prime. -/

namespace RationalEuler
open NumberField IsDedekindDomain Rat.HeightOneSpectrum
abbrev Places := HeightOneSpectrum (𝓞 ℚ)

theorem generator_injective : Function.Injective (natGenerator (R := 𝓞 ℚ)) := by
  intro x y h
  exact primesEquiv.injective (Subtype.ext h)

theorem card_prime (v : Places) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = natGenerator v := by
  let : Fact (Nat.Prime (primesEquiv v).val) := ⟨(primesEquiv v).property⟩
  let : NeZero (primesEquiv v).val := ⟨(primesEquiv v).property.ne_zero⟩
  let e := IsLocalRing.ResidueField.mapEquiv (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e' := e.trans (PadicInt.residueField (p := (primesEquiv v).val))
  exact (Nat.card_congr e'.toEquiv).trans (by rw [Nat.card_eq_fintype_card,ZMod.card]; rfl)

theorem generators_northcott : Northcott (fun v : Places => natGenerator v) :=
  ⟨fun n => (Set.finite_Iic n).preimage generator_injective.injOn⟩
end RationalEuler

namespace RationalEuler
open ArithmeticFunction Finset Filter
open scoped Topology
private def agrees (p : ℕ) (f g : ArithmeticFunction ℤ) : Prop := ∀ k, f (p^k)=g (p^k)
private theorem agrees_mul {p : ℕ} (hp : p.Prime) {a b c d : ArithmeticFunction ℤ}
    (ha : agrees p a b) (hc : agrees p c d) : agrees p (a*c) (b*d) := by
  intro k
  rw [mul_apply,mul_apply]
  apply sum_congr rfl
  intro t ht
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal ht))
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal ht))
  rw [hi,hj,ha,hc]

private theorem other_factor (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : q ≠ p)
    (F : PowerSeries ℤ) (one : F.constantCoeff=1) : agrees p (ofPowerSeries q F) 1 := by
  intro k
  cases k with
  | zero => simp [ofPowerSeries_apply_one,one]
  | succ k =>
    have nz : p^(k+1)≠1 := (one_lt_pow₀ hp.one_lt (by omega)).ne'
    rw [ofPowerSeries_apply hq.one_lt,Function.extend_apply',ArithmeticFunction.one_apply_ne nz]
    · rfl
    · rintro ⟨a,e⟩
      have dv : p ∣ q^a := e ▸ dvd_pow_self p (by omega)
      exact ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow dv)).symm

theorem read_euler {ι : Type*} (q : ι → ℕ) [Northcott q]
    (prime : ∀ i, (q i).Prime) (inj : Function.Injective q)
    (F : ι → PowerSeries ℤ) (one : ∀ i, (F i).constantCoeff=1) (i : ι) (k : ℕ) :
    eulerProduct (fun j => ofPowerSeries (q j) (F j)) ((q i)^k) = (F i).coeff k := by
  classical
  let f (j : ι) := ofPowerSeries (q j) (F j)
  let g (j : ι) : ArithmeticFunction ℤ := if j=i then f i else 1
  have agree (j : ι) : agrees (q i) (f j) (g j) := by
    by_cases e : j=i
    · subst j; simp [g,agrees]
    · simpa [f,g,e] using other_factor _ _ (prime i) (prime j) (fun h => e (inj h)) (F j) (one j)
  have product (s : Finset ι) : agrees (q i) (∏ j ∈ s, f j) (∏ j ∈ s, g j) := by
    induction s using Finset.induction_on with
    | empty => simp [agrees]
    | insert a s ha ih => simpa [prod_insert ha] using agrees_mul (prime i) (agree a) ih
  have ev := tendsTo_eulerProduct_ofPowerSeries q F one ((q i)^k)
  obtain ⟨s, h, hi⟩ := (ev.and (Filter.eventually_ge_atTop ({i} : Finset ι))).exists
  rw [←h,product s k]
  have inside : i ∈ s := hi (by simp)
  simpa [g,f,Finset.prod_ite_eq',inside] using ofPowerSeries_apply_pow (prime i).one_lt (F i) k
end RationalEuler

namespace RationalEuler
open WeierstrassCurve

theorem local_inverse_quadratic (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    ∃ A B : ℤ, (1 - PowerSeries.C A * PowerSeries.X +
      PowerSeries.C B * PowerSeries.X^2) * W.localPowerSeries R = 1 := by
  classical
  obtain ⟨A,B,eq⟩ : ∃ A B : ℤ, W.localPolynomial R =
      1-Polynomial.C A * Polynomial.X + Polynomial.C B * Polynomial.X^2 := by
    unfold localPolynomial
    split
    · exact ⟨_,_,rfl⟩
    · split
      · exact ⟨1,0,by simp⟩
      · split
        · exact ⟨-1,0,by simp⟩
        · exact ⟨0,0,by simp⟩
  have hc : PowerSeries.constantCoeff (W.localPolynomial R : PowerSeries ℤ) = 1 := by rw [eq]; simp
  refine ⟨A,B,?_⟩
  have h := PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 hc
  change (W.localPolynomial R : PowerSeries ℤ) * (W.localPowerSeries R) = 1 at h
  rw [eq] at h
  simpa only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow] using h

theorem local_steps {G : PowerSeries ℤ} {A B : ℤ}
    (h : (1-PowerSeries.C A * PowerSeries.X + PowerSeries.C B * PowerSeries.X^2)*G=1) :
    G.coeff 1 = A*G.coeff 0 ∧
    ∀ j, G.coeff (j+2) = A*G.coeff (j+1) - B*G.coeff j := by
  rw [add_mul,sub_mul,one_mul,mul_assoc,mul_assoc] at h
  have calc_at (n : ℕ) := congrArg (PowerSeries.coeff n) h
  have xcoef (j : ℕ) : (PowerSeries.X * G).coeff j = if 1 ≤ j then G.coeff (j-1) else 0 := by
    simpa only [pow_one] using PowerSeries.coeff_X_pow_mul' G 1 j
  have first := calc_at 1
  simp only [map_add,map_sub,PowerSeries.coeff_C_mul] at first
  rw [xcoef,PowerSeries.coeff_X_pow_mul'] at first
  simp at first
  refine ⟨by simp; omega,?_⟩
  intro j
  have step := calc_at (j+2)
  simp only [map_add,map_sub,PowerSeries.coeff_C_mul] at step
  rw [xcoef,PowerSeries.coeff_X_pow_mul'] at step
  simp at step
  omega

end RationalEuler

namespace RationalEuler
open ArithmeticFunction
theorem all_prime_steps (f : ArithmeticFunction ℤ) (mult : f.IsMultiplicative)
    (p : ℕ) (hp : p.Prime) (A B : ℤ) (hfirst : f p=A*f 1)
    (hstep : ∀ k, f (p^(k+2)) = A*f (p^(k+1))-B*f (p^k)) (m : ℕ) :
    f (p*m) = A*f m-B*(if p ∣ m then f (m/p) else 0) := by
  rcases eq_or_ne m 0 with rfl|hm
  · simp
  obtain ⟨k,t,ht,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have cop := hp.coprime_iff_not_dvd.mpr ht
  have fact (k : ℕ) : f (p^k*t)=f (p^k)*f t := mult.map_mul_of_coprime (cop.pow_left k)
  cases k with
  | zero =>
    simpa [ht,hfirst,mult.1] using mult.map_mul_of_coprime cop
  | succ k =>
    have eq : p^(k+1)*t=p*(p^k*t) := by ring
    have div : (p^(k+1)*t)/p=p^k*t := by rw [eq,Nat.mul_div_cancel_left _ hp.pos]
    have dv : p ∣ p^(k+1)*t := ⟨_,eq⟩
    rw [if_pos dv,div,show p*(p^(k+1)*t)=p^(k+2)*t by ring,fact,fact,fact,hstep]
    ring

end RationalEuler

namespace RationalEuler
open WeierstrassCurve ArithmeticFunction NumberField IsDedekindDomain Rat.HeightOneSpectrum
noncomputable section

private def series (W : WeierstrassCurve ℚ) (v : Places) : PowerSeries ℤ :=
  (W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
private theorem unit_series (W : WeierstrassCurve ℚ) (v : Places) : (series W v).constantCoeff=1 :=
  by simp [series,localPowerSeries]
private theorem euler_eq (W : WeierstrassCurve ℚ) :
    W.LFunction = eulerProduct (fun v : Places => ofPowerSeries (natGenerator v) (series W v)) := by
  unfold LFunction localEulerFactor
  simp_rw [card_prime]
  rfl

theorem source_multiplicative (W : WeierstrassCurve ℚ) : W.LFunction.IsMultiplicative := by
  rw [euler_eq]
  exact isMultiplicative_eulerProduct _ (fun v => isMultiplicative_ofPowerSeries_of_isPrimePow _
    (prime_natGenerator v).isPrimePow _ (unit_series W v))

theorem source_coefficients (W : WeierstrassCurve ℚ) (v : Places) (k : ℕ) :
    W.LFunction ((natGenerator v)^k) = (series W v).coeff k := by
  let := generators_northcott
  rw [euler_eq]
  exact read_euler _ prime_natGenerator generator_injective _ (unit_series W) v k

theorem integer_hecke (W : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    ∃ A B : ℤ, ∀ m : ℕ, W.LFunction (p*m) =
      A * W.LFunction m - B*(if p ∣ m then W.LFunction (m/p) else 0) := by
  let v : Places := primesEquiv.symm ⟨p,hp⟩
  have vp : natGenerator v=p := congrArg Subtype.val (primesEquiv.apply_symm_apply ⟨p,hp⟩)
  obtain ⟨A,B,pol⟩ := local_inverse_quadratic (v.adicCompletionIntegers ℚ)
    (W.baseChange (v.adicCompletion ℚ))
  have stages := local_steps pol
  have eval (k : ℕ) : W.LFunction (p^k)=(series W v).coeff k := vp ▸ source_coefficients W v k
  refine ⟨A,B,all_prime_steps _ (source_multiplicative W) p hp A B ?_ ?_⟩
  · simpa only [pow_zero,pow_one] using ((eval 1).trans (stages.1.trans (congrArg (A*·) (eval 0).symm)))
  · intro k
    rw [eval,eval,eval]
    exact stages.2 k

end
end RationalEuler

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

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro E _ g hg
  obtain ⟨c,_,h⟩ := RationalEuler.squarefree_divisor_expansion E g hg
  exact ⟨c,h⟩
