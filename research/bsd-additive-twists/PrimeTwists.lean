import Mathlib

namespace RationalTwists
open Finset

/-- For any modulus, the centered unit coefficients recover a weight
whose values off the unit group all agree with its specified constant. -/
theorem residue_expansion {q : ℕ} [NeZero q] (w : ZMod q → ℂ) (c : ℂ)
    (outside : ∀ x : ZMod q, ¬ IsUnit x → w x = c) :
    ∃ A : DirichletCharacter ℂ q → ℂ, ∀ x : ZMod q, w x = c + ∑ χ, A χ * χ x := by
  classical
  let coeff (χ : DirichletCharacter ℂ q) :=
    ∑ u : (ZMod q)ˣ, ((w (u : ZMod q) - c) / (q.totient : ℂ)) * χ ((u : ZMod q)⁻¹)
  refine ⟨coeff, fun x => ?_⟩
  have nn : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have rearrange : (∑ χ : DirichletCharacter ℂ q, coeff χ * χ x) =
      ∑ u : (ZMod q)ˣ, ((w (u : ZMod q) - c) / (q.totient : ℂ)) *
          (if (u : ZMod q) = x then (q.totient : ℂ) else 0) := by
    simp only [coeff,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [←Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit x]
  rw [rearrange]
  by_cases hx : IsUnit x
  · obtain ⟨v,rfl⟩ := hx
    simp only [Units.val_inj,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    field_simp
    ring
  · have ne (u : (ZMod q)ˣ) : (u : ZMod q) ≠ x := fun e => hx (e ▸ u.isUnit)
    simp [ne,outside x hx]

theorem residue_expansion_iff {q : ℕ} [NeZero q] (w : ZMod q → ℂ) (c : ℂ) :
    (∃ A : DirichletCharacter ℂ q → ℂ, ∀ x : ZMod q, w x = c + ∑ χ, A χ * χ x) ↔
      ∀ x : ZMod q, ¬IsUnit x → w x = c := by
  constructor
  · rintro ⟨A,h⟩ x hx
    simpa [fun χ : DirichletCharacter ℂ q => χ.map_nonunit hx] using h x
  · exact residue_expansion w c
end RationalTwists

namespace RationalTwists
open Finset
noncomputable section

def twist {q : ℕ} (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) : ℕ → ℂ :=
  fun n => χ (n : ZMod q) * f n

/-- The common archimedean factor in the registered (weight two) normalization. -/
def gammaFactor (s : ℂ) : ℂ := ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s

def Continues (f : ℕ → ℂ) : Prop :=
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0:ℝ) 2 → ‖L s‖ ≤ M) ∧
    ∀ s : ℂ, 3/2 < s.re → L s = gammaFactor s * LSeries f s

theorem completed_combination {ι : Type*} [Fintype ι]
    (A : ι → ℂ) (f : ι → ℕ → ℂ)
    (summable : ∀ i (s : ℂ), 3/2 < s.re → LSeriesSummable (f i) s)
    (known : ∀ i, Continues (f i)) : Continues (∑ i, A i • f i) := by
  classical
  choose L hL major hEq using known
  choose M hM using major
  refine ⟨fun s => ∑ i, A i * L i s, ?_, ⟨∑ i, ‖A i‖ * M i, ?_⟩, ?_⟩
  · exact Differentiable.fun_sum (fun i _ => (hL i).const_mul _)
  · intro s hs
    exact (norm_sum_le ..).trans (sum_le_sum (fun i _ =>
      by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM i s hs) (norm_nonneg _)))
  · intro s hs
    rw [LSeries_sum (fun i _ => (summable i s hs).smul (A i)),Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hEq i s hs, LSeries_smul]
    ring

theorem completed_residue {q : ℕ} [NeZero q] (w : ZMod q → ℂ) (c : ℂ)
    (outside : ∀ x : ZMod q, ¬IsUnit x → w x = c)
    (f : ℕ → ℂ) (summable : ∀ s : ℂ, 3/2 < s.re → LSeriesSummable f s)
    (ordinary : Continues f) (multiplicative : ∀ χ : DirichletCharacter ℂ q, Continues (twist χ f)) :
    Continues (fun n => f n * w (n : ZMod q)) := by
  classical
  obtain ⟨A,hA⟩ := residue_expansion w c outside
  let d : Option (DirichletCharacter ℂ q) → ℂ := Option.elim' c A
  let b : Option (DirichletCharacter ℂ q) → ℕ → ℂ := Option.elim' f (fun χ => twist χ f)
  have eq : (fun n => f n * w (n : ZMod q)) = ∑ i, d i • b i := by
    funext n
    rw [Fintype.sum_option,hA, mul_add,Finset.mul_sum,Pi.add_apply,Finset.sum_apply]
    simp only [b,d,Option.elim'_none,Option.elim'_some,Pi.smul_apply,smul_eq_mul,twist]
    congr 1
    · ring
    · apply sum_congr rfl; intro i _; ring
  rw [eq]
  apply completed_combination
  · intro i s hs
    cases i with
    | none => exact summable s hs
    | some χ => exact χ.LSeriesSummable_mul (summable s hs)
  · intro i
    cases i with
    | none => exact ordinary
    | some χ => exact multiplicative χ

theorem completed_prime_twist {p : ℕ} [Fact p.Prime] (a : ℤ) (f : ℕ → ℂ)
    (summable : ∀ s : ℂ, 3/2 < s.re → LSeriesSummable f s)
    (ordinary : Continues f) (multiplicative : ∀ χ : DirichletCharacter ℂ p, Continues (twist χ f)) :
    Continues (fun n : ℕ => f n * Complex.exp (2 * Real.pi * Complex.I * n * ((a:ℂ)/p))) := by
  classical
  let w (x : ZMod p) : ℂ := ZMod.stdAddChar ((a : ZMod p)*x)
  have extn (n : ℕ) : w (n : ZMod p) = Complex.exp (2 * Real.pi * Complex.I * n * ((a:ℂ)/p)) := by
    change ZMod.stdAddChar _ = _
    rw [show (a : ZMod p)*(n : ZMod p) = ((a*(n:ℤ):ℤ) : ZMod p) by push_cast; rfl,
      ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring
  simpa only [extn] using completed_residue w (w 0) (fun x hx =>
    congrArg w (not_not.mp (fun h => hx (isUnit_iff_ne_zero.mpr h)))) f summable ordinary multiplicative
#print axioms completed_prime_twist
end
end RationalTwists

namespace RationalTwists

/-- The prime-denominator case of the normalized rational additive-twist step,
with the elliptic L-series coefficients and archimedean factor in its registration. -/
theorem registered_prime_denominator (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (r : ℚ) (hp : r.den.Prime)
    (absConv : ∀ s : ℂ, 3/2 < s.re → LSeriesSummable (fun n => (E.LFunction n : ℂ)) s)
    (ordinary : Continues (fun n => (E.LFunction n : ℂ)))
    (multiplicative : ∀ χ : DirichletCharacter ℂ r.den, Continues (twist χ (fun n => (E.LFunction n : ℂ)))) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0:ℝ) 2 → ‖L s‖ ≤ M) ∧
      ∀ s : ℂ, 3/2 < s.re → L s = ((2 * Real.pi : ℝ) : ℂ)^(-s) * Complex.Gamma s *
        LSeries (fun n : ℕ => (E.LFunction n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))) s := by
  let : Fact r.den.Prime := ⟨hp⟩
  have hr : ((r : ℝ) : ℂ) = (r.num : ℂ) / r.den := by
    rw [Complex.ofReal_ratCast, Rat.cast_def]
  simpa only [Continues, gammaFactor, hr] using
    completed_prime_twist (p:=r.den) r.num _ absConv ordinary multiplicative
#print axioms registered_prime_denominator
end RationalTwists

namespace RationalTwists
open Finset

/-- A single modulus suffices exactly for primes, among moduli q≥2,
for the standard primitive additive character. -/
theorem standard_expansion_iff_prime {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    (∃ c : ℂ, ∃ A : DirichletCharacter ℂ q → ℂ, ∀ x : ZMod q,
      ZMod.stdAddChar x = c + ∑ χ, A χ * χ x) ↔ q.Prime := by
  constructor
  · rintro ⟨c,A,h⟩
    by_contra hn
    let p := q.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hlt : p<q := (Nat.not_prime_iff_minFac_lt hq).mp hn
    have hd : p ∣ q := Nat.minFac_dvd q
    have hx : ¬IsUnit (p : ZMod q) := by
      rw [ZMod.isUnit_iff_coprime,hp.coprime_iff_not_dvd]; simpa
    have zero_nonunit : ¬ IsUnit (0 : ZMod q) := by
      rw [← Nat.cast_zero, ZMod.isUnit_iff_coprime]
      simpa using (show q ≠ 1 by omega)
    have off := (residue_expansion_iff (fun x : ZMod q => ZMod.stdAddChar x) c).mp ⟨A,h⟩
    have equal := ZMod.injective_stdAddChar ((off _ hx).trans (off 0 zero_nonunit).symm)
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff ..).mp equal))
  · intro hp
    let : Fact q.Prime := ⟨hp⟩
    refine ⟨ZMod.stdAddChar (0 : ZMod q),residue_expansion _ _ ?_⟩
    intro x hx
    have e : x=0 := not_not.mp (fun h => hx (isUnit_iff_ne_zero.mpr h))
    rw [e]
#print axioms standard_expansion_iff_prime
end RationalTwists
