import FixedShell
import Reference
namespace NanoconeShellLiteral
open OMA.S_oeis_a197988 Equiv MulAction NanoconePlanarCut

theorem official {n} (hn : 0<n) {g : Perm (Fin 3)} (rot : g*g≠1)
    (c : Classes (boundary n)) (z : Perm (Fin 3) ⧸ NanoconeAudit.actual n c) (fixed : g • z=z) :
    let M := c.out.val
    let R := (inside M).filter (fun F=>∃ d∈outside M, M.flip d∈F)
    (∀ x : Fin M.size,
      (∃ d∈outside M, M.turn.SameCycle d x) →
      (∃ e∈outside M, M.turn.SameCycle e (M.flip x)) → x∈outside M ∨ M.flip x∈outside M) ∧
    R.card=3*n ∧ (R.filter (fun F=>F.card=5)).card=3 ∧ (R.filter (fun F=>F.card=6)).card=3*n-3 ∧
    ∀ F∈R, ∃! d, d∈outside M ∧ degree M d=3 ∧ M.flip d∈F := by
  have witness : Nonempty (fixedBy (Perm (Fin 3) ⧸ ConeCount.Symmetric.symmetry n c) g) := by
    rw [←NanoconeAudit.agrees]
    exact ⟨⟨z,fixed⟩⟩
  obtain ⟨zz⟩ := witness
  have H := NanoconeFixedShell.marked hn rot (⟨c,zz⟩ : ConeCount.Symmetric.fixed n g)
  have seteq : NanoconeRimChords.rimFaces c.out.val=(inside c.out.val).filter (fun F=>∃ d∈outside c.out.val,c.out.val.flip d∈F) := by
    ext F;simp only [NanoconeRimChords.rimFaces,Finset.mem_filter,NanoconeRotation.rim]
  have shell := H.2
  simp only [seteq,NanoconeRimStarts.starts] at shell
  refine ⟨?_,shell⟩
  intro x a b
  by_contra! bad
  exact H.1 x ⟨a,b,bad.1,bad.2⟩
end NanoconeShellLiteral
#print axioms NanoconeShellLiteral.official
