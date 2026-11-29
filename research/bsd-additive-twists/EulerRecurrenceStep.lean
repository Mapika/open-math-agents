import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1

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
/-- Complex-coefficient form suitable for the completed additive-twist reduction. -/
theorem complex_hecke (W : WeierstrassCurve ℚ) :
    ∀ p : ℕ, p.Prime → ∃ A B : ℂ, ∀ m : ℕ,
      (W.LFunction (p*m) : ℂ) =
        A*(W.LFunction m : ℂ) - B*(if p ∣ m then (W.LFunction (m/p):ℂ) else 0) := by
  intro p hp
  obtain ⟨A,B,h⟩ := integer_hecke W p hp
  refine ⟨A,B,fun m => ?_⟩
  have e := h m
  by_cases hm : p ∣ m <;> simp [hm] at e ⊢ <;> exact_mod_cast e
end RationalEuler

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro E _
  exact RationalEuler.complex_hecke E
