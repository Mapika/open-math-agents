import Reduction
import NanoconeOrbits
open OMA.S_oeis_a197988 OMA.R_oeis_a197988_R1 PowerSeries MulAction
open scoped Pointwise
namespace NanoconeAudit
noncomputable def actual (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 3)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 3) : Set (Fin M.size) :=
      let j := (2*n+1)*i.val
      let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
      let z := (face M ^ k) d
      {z,M.flip z}
    let D : Subgroup (Equiv.Perm (Fin M.size)) :=
      Subgroup.centralizer {M.flip} ⊓
      (stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
    exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}

theorem agrees (n : ℕ) (c : Classes (boundary n)) : actual n c = ConeCount.Symmetric.symmetry n c := by
  classical
  have anchor : ∃ d ∈ outside c.out.val, boundaryWord c.out.val d = boundary n ∨
      boundaryWord c.out.val d = (boundary n).reverse := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a⟩ := c.out.property
    exact a
  unfold actual
  dsimp only
  rw [dif_pos anchor]
  conv_rhs => rw [←Subgroup.closure_eq (ConeCount.Symmetric.symmetry n c)]
  congr 1

noncomputable def actualCount (n : ℕ) (g : Equiv.Perm (Fin 3)) :=
  Nat.card (Σ c : Classes (boundary n), fixedBy ((Equiv.Perm (Fin 3)) ⧸ actual n c) g)

theorem agreeCount (n : ℕ) (g : Equiv.Perm (Fin 3)) :
    actualCount n g = Nat.card (ConeCount.Symmetric.fixed n g) := by
  unfold actualCount
  have same : actual n = ConeCount.Symmetric.symmetry n := funext (agrees n)
  exact congrArg (fun S : Classes (boundary n) → Subgroup (Equiv.Perm (Fin 3)) =>
    Nat.card (Σ c, fixedBy ((Equiv.Perm (Fin 3)) ⧸ S c) g)) same

theorem prior1 : H1 ↔ (∃ m : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < m n ∧ (fun n g => Nat.card (ConeCount.Symmetric.fixed n g)) n 1=m n) ∧
    (PowerSeries.mk fun n : ℕ => if n=0 then 0 else (m n : ℚ)) * ((1-X)^4*(1+X+X^2)) = X*(X^4+2*X^3+6*X^2+2*X+1)) := by
  change (∃ m : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < m n ∧ actualCount n 1=m n) ∧
    (PowerSeries.mk fun n : ℕ => if n=0 then 0 else (m n : ℚ)) * ((1-X)^4*(1+X+X^2)) = X*(X^4+2*X^3+6*X^2+2*X+1)) ↔ _
  simp only [agreeCount]

theorem prior2 : H2 ↔ (∃ r : ℕ → ℕ, (∀ n : ℕ, 0 < n → ∀ g : Equiv.Perm (Fin 3), g ≠ 1 → g*g = 1 → (fun n g => Nat.card (ConeCount.Symmetric.fixed n g)) n g=r n) ∧
    (PowerSeries.mk fun n : ℕ => if n=0 then 0 else (r n : ℚ)) * ((1-X)^2*(1+X)^2*(1+X+X^2)) = X*(2*X^5+3*X^4+4*X^3+4*X^2+4*X+1)) := by
  change (∃ r : ℕ → ℕ, (∀ n : ℕ, 0 < n → ∀ g : Equiv.Perm (Fin 3), g ≠ 1 → g*g = 1 → actualCount n g=r n) ∧
    (PowerSeries.mk fun n : ℕ => if n=0 then 0 else (r n : ℚ)) * ((1-X)^2*(1+X)^2*(1+X+X^2)) = X*(2*X^5+3*X^4+4*X^3+4*X^2+4*X+1)) ↔ _
  simp only [agreeCount]

theorem prior3 : H3 ↔ (∀ n : ℕ, 0 < n → ∀ g : Equiv.Perm (Fin 3), g*g ≠ 1 → (fun n g => Nat.card (ConeCount.Symmetric.fixed n g)) n g=n) := by
  change (∀ n : ℕ, 0 < n → ∀ g : Equiv.Perm (Fin 3), g*g ≠ 1 → actualCount n g=n) ↔ _
  simp only [agreeCount]

theorem target : H1 → H2 → H3 → (∀ n : ℕ, 0<n → Finite (Classes (boundary n))) ∧
    series*((1-X)^4*(1+X)^2*(1+X+X^2))=(X^7+X^5+X^4+2*X^3+2*X+1)*X := OMA.R_oeis_a197988_R1.main
end NanoconeAudit
#print axioms NanoconeAudit.agrees
#print axioms NanoconeAudit.prior1
#print axioms NanoconeAudit.prior2
#print axioms NanoconeAudit.prior3
#print axioms NanoconeAudit.target
