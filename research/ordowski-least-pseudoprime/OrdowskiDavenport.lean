import BuffettDavenport
import OMAReductions.R_oeis_a317851_R1

/-!
Specialization of the van Emde Boas–Kruyswijk–Meshulam bound for Ordowski's
A317851 reduction. Marcus Buffett proved the imported Mesh1057.davenport in
open-math-agents PR 3735. Dugongue's PR 3047 already uses the same unit lift
and product argument for the Alford–Granville–Pomerance infinitude proof.
The quantitative prime reservoir is the remaining hypothesis for A317851.
-/
namespace OrdowskiDavenport

/-- The displayed threshold uses the actual cardinality and exponent of the
unit group. The indices are distinct integers; their residues may coincide. -/
theorem unit_subproduct (L : ℕ) (hL : 0 < L) (S : Finset ℕ)
    (units : ∀ r∈S, Nat.Coprime r L)
    (size : (ArithmeticFunction.carmichael L : ℝ) *
      (1 + Real.log ((L.totient : ℝ) / ArithmeticFunction.carmichael L)) ≤ S.card) :
    ∃ T⊆S, T.Nonempty ∧ (∏ r∈T,r) ≡ 1 [MOD L] := by
  classical
  let : NeZero L := ⟨hL.ne'⟩
  let g (r : ℕ) : (ZMod L)ˣ :=
    if h : r.Coprime L then ZMod.unitOfCoprime r h else 1
  have order : Nat.card (ZMod L)ˣ = L.totient := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  obtain ⟨T,sub,ne,prod⟩ := Mesh1057.davenport (ZMod L)ˣ S g (by
    simpa only [order,← ArithmeticFunction.carmichael_eq_exponent hL.ne'] using size)
  refine ⟨T,sub,ne,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  have value : ((∏ r∈T,g r : (ZMod L)ˣ) : ZMod L) = 1 := by rw [prod]; rfl
  rw [Units.coe_prod] at value
  have H : ((∏ r∈T,r : ℕ) : ZMod L) = 1 := by
    rw [Nat.cast_prod,←value]
    exact Finset.prod_congr rfl (fun r hr => by simp only [g,dif_pos (units r (sub hr)),ZMod.coe_unitOfCoprime])
  simpa only [Nat.cast_one] using H

theorem h2 : OMA.R_oeis_a317851_R1.H2 := by
  intro L hL S hs units
  have pos : 0 < L := by omega
  have lam : 0 < ArithmeticFunction.carmichael L :=
    Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient L) (Nat.totient_pos.mpr pos)
  have lam1 : (1:ℝ) ≤ ArithmeticFunction.carmichael L := by exact_mod_cast lam
  have tot : (0:ℝ) < L.totient := by exact_mod_cast Nat.totient_pos.mpr pos
  have logle : Real.log ((L.totient:ℝ) / ArithmeticFunction.carmichael L) ≤ Real.log L :=
    Real.log_le_log (div_pos tot (by positivity))
      ((div_le_self tot.le lam1).trans (by exact_mod_cast Nat.totient_le L))
  apply unit_subproduct L pos S units
  calc
    _ ≤ (ArithmeticFunction.carmichael L:ℝ)*(1+Real.log L) := by gcongr
    _ ≤ _ := Nat.le_ceil _
    _ ≤ (S.card : ℝ) := by rw [hs]; push_cast; linarith

theorem from_reservoir (h : OMA.R_oeis_a317851_R1.H1) :
    type_of% @OMA.S_oeis_a317851.main := OMA.R_oeis_a317851_R1.main h h2
end OrdowskiDavenport
