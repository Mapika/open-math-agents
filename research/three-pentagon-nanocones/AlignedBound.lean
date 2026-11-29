import ReceiverMass
import EdgeMass
namespace NanoconeParity
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCore NanoconeRimChords NanoconeInnerShell NanoconeRimEdges NanoconeSectors Finset Equiv
noncomputable section

theorem aligned_core_bound {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g)
    (aligned:∀ F∈rimFaces v.1.out.val, F.card=5 ↔ (contacts v.1.out.val F).card=3) :
    n-2 ≤ (core v.1.out.val).card := by
  let M:=v.1.out.val
  let Z:=((rimFaces M).filter fun F=>(F∩innerDarts M).card=0).card
  have occ:=receiver_bound hn rot v
  have count:=inner_mass hn rot v
  have dark:=receiver_mass hn rot v aligned
  have hist:=histogram hn rot v
  change (Z=3 ∧ _ ∧ _) ∨ (Z=0 ∧ _ ∧ _) at hist
  change 3*n≤(receivers M).card+Z at occ
  change (innerMark M).card=6*(n-1)+6*(core M).card at count
  change 2*(3*(receivers M).card-3*n)≤(innerMark M).card at dark
  change n-2≤(core M).card
  omega

theorem aligned_three_exact {g:Perm (Fin 3)} (rot:g*g≠1) (v:ConeCount.Symmetric.fixed 3 g)
    (aligned:∀ F∈rimFaces v.1.out.val, F.card=5 ↔ (contacts v.1.out.val F).card=3) :
    let M:=v.1.out.val
    core M={exposed (core M)} ∧ (exposed (core M)).card=6 := by
  have positive:=aligned_core_bound (by decide) rot v aligned
  rcases aligned_three rot v aligned with empty|filled
  · rw [empty,card_empty] at positive;omega
  · exact filled
end
end NanoconeParity
#print axioms NanoconeParity.aligned_core_bound
#print axioms NanoconeParity.aligned_three_exact
