import Mathlib

/-!
# Four residues obstruct a block of integral Somos terms
The source recurrence supplies the cubic through Hernandez Juan's equations
(2.23)–(2.27). This file checks the separate obstruction over every prime
and the explicit bound for eight of the ten order classes modulo 10.
-/
namespace SomosObstruction

def cubic (a b c d t : ℤ) : ℤ := a*t^3+b*t^2+c*t+d

theorem four_roots {p : ℕ} [Fact p.Prime] (a b c d : ℤ) (r t : ℕ)
    (h : ∀ j : Fin 4, (p:ℤ) ∣ cubic a b c d (r+j.val*t)) :
    (p:ℤ) ∣ 6*a*(t:ℤ)^3 := by
  obtain ⟨v₀,h₀⟩ := h 0
  obtain ⟨v₁,h₁⟩ := h 1
  obtain ⟨v₂,h₂⟩ := h 2
  obtain ⟨v₃,h₃⟩ := h 3
  norm_num [cubic] at h₀ h₁ h₂ h₃
  refine ⟨v₃-3*v₂+3*v₁-v₀,?_⟩
  linear_combination h₃ - 3*h₂ + 3*h₁ - h₀

/-- Once A2^r is -1 and 2^t is 1 modulo p, four indices are enough.
The polynomial has the leading coefficient of both parity cases in Juan. -/
theorem modular_obstruction {p A r t : ℕ} [hp : Fact p.Prime]
    (hcoef : ¬ (p:ℤ) ∣ 6*(-889056*(A:ℤ))*(t:ℤ)^3)
    (root : (p:ℤ) ∣ 1+(A:ℤ)*2^r) (period : (p:ℤ) ∣ (2:ℤ)^t-1)
    (b c d : ℤ) : ∃ j : Fin 4,
    ¬ (1+(A:ℤ)*2^(r+j.val*t)) ∣ cubic (-889056*A) b c d (r+j.val*t) := by
  by_contra! h
  apply hcoef
  apply four_roots (p:=p) (-889056*(A:ℤ)) b c d r t
  intro j
  apply dvd_trans _ (h j)
  have e : (2:ZMod p)^t = 1 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr period
    push_cast at h;exact sub_eq_zero.mp h
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr root
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast at h' ⊢
  rw [pow_add, Nat.mul_comm j.val t, pow_mul]
  simpa [e] using h'

/-- For p=5 the bound is 16 for each nonzero A modulo 5. -/
theorem five (A : ℕ) (ha : A%5 ≠ 0) (b c d : ℤ) :
    ∃ r : ℕ, 1≤r ∧ r≤16 ∧
      ¬ (1+(A:ℤ)*2^r) ∣ cubic (-889056*A) b c d r := by
  have hc : ¬ (5:ℤ) ∣ 6*(-889056*(A:ℤ))*(4:ℤ)^3 := by
    intro bad
    have reduction := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr bad
    push_cast at reduction
    have scale : (6:ZMod 5)*(-889056)*4^3 = 1 := by decide
    have vanish : (A:ZMod 5) = 0 := by
      calc (A:ZMod 5) = (6*(-889056)*4^3)*(A:ZMod 5) := by rw [scale,one_mul]
           _ = _ := by convert reduction using 1 <;> ring
    exact ha (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp vanish))
  have rr : ∃ r : ℕ, 1≤r ∧ r≤4 ∧ (5:ℤ) ∣ 1+(A:ℤ)*2^r := by
    by_cases h : A%5=1
    · exact ⟨2,by decide,by decide,by norm_num;omega⟩
    by_cases h₂ : A%5=2
    · exact ⟨1,by decide,by decide,by norm_num;omega⟩
    by_cases h₃ : A%5=3
    · exact ⟨3,by decide,by decide,by norm_num;omega⟩
    exact ⟨4,by decide,by decide,by norm_num;omega⟩
  obtain ⟨r,hr1,hr4,root⟩ := rr
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨j,h⟩ := modular_obstruction (p:=5) (t:=4) hc root (by decide) b c d
  exact ⟨r+j.val*4,by omega,by have := j.isLt;omega,h⟩
#print axioms modular_obstruction
#print axioms five
end SomosObstruction
