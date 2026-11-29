import CornerTypes
/-! Exact histogram of the inner side lengths of a rotation-fixed first shell. -/
namespace NanoconeSectors
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts NanoconeRimChords NanoconeRimEdges NanoconeInnerShell Equiv
noncomputable section
theorem histogram {g : Perm (Fin 3)} {n} (hn : 0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g) :
    let M:=v.1.out.val
    let N (j : ℕ):=((rimFaces M).filter fun F=>(F∩innerDarts M).card=j).card
    (N 0=3 ∧ N 1=0 ∧ N 2=3*n-3) ∨ (N 0=0 ∧ N 1=6 ∧ N 2=3*n-6) := by
  classical
  let M:=v.1.out.val
  let R:=rimFaces M
  let C:=R.filter fun F=>(contacts M F).card=3
  let P:=pentagons M
  let H (j:ℕ):=R.filter fun F=>(F∩innerDarts M).card=j
  have hp : IsPatch (boundary n) M:=v.1.out.property
  have rp := (NanoconeFixedShell.marked hn rot v).2.1
  change R.card=3*n at rp
  have pp : P.card=3 := hp.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cc,kind⟩ := corner_types hn rot v
  change C.card=3 at cc
  change C=P ∨ Disjoint C P at kind
  have CR : C⊆R := Finset.filter_subset ..
  have PR : P⊆R := by
    obtain ⟨h,cf,ct,ord,ne⟩:=NanoconeMarkedRotation.fixed_class_lift hn rot v
    intro F hf
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,
      every_pentagon_on_rim hp cf ct (preserves_outside hn hp cf ct) ord ne F hf⟩
  have types (F) (rf:F∈R) :
      (F∈H 0 ↔ F∈P ∧ F∈C) ∧
      (F∈H 1 ↔ (F∈P ∧ F∉C) ∨ (F∉P ∧ F∈C)) ∧
      (F∈H 2 ↔ F∉P ∧ F∉C) := by
    have ins := (Finset.mem_filter.mp rf).1
    have sz:=hp.2.2.2.2.2.2.2.2.2.1 F ins
    obtain ⟨gap,cnt⟩:=face_data hn rot v F rf
    change (contacts M F).card=2 ∨ (contacts M F).card=3 at gap
    change (F∩innerDarts M).card=F.card-((contacts M F).card+2) at cnt
    simp only [H,P,pentagons,C,Finset.mem_filter,rf,true_and,ins,cnt]
    omega
  have within (j) : H j⊆R := Finset.filter_subset ..
  change ((H 0).card=3 ∧ (H 1).card=0 ∧ (H 2).card=3*n-3) ∨ _
  rcases kind with eqn|dis
  · left
    have h0 : H 0=P := by
      ext F;by_cases h:F∈R
      · rw [(types F h).1,eqn];simp
      · exact iff_of_false (fun z=> h (within _ z)) (fun z=> h (PR z))
    have h1 : H 1=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro F hf
      have T:=(types F (within _ hf)).2.1.mp hf
      simp [eqn] at T
    have h2 : H 2=R\P := by
      ext F;by_cases h:F∈R
      · rw [(types F h).2.2,Finset.mem_sdiff,eqn];simp [h]
      · exact iff_of_false (fun z=>h (within _ z)) (fun z=>h (Finset.mem_sdiff.mp z).1)
    simp [h0,h1,h2,Finset.card_sdiff_of_subset PR,pp,rp]
  · right
    have h0 : H 0=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro F hf
      obtain ⟨p,c⟩:=(types F (within _ hf)).1.mp hf
      exact Finset.disjoint_left.mp dis c p
    have h1 : H 1=P∪C := by
      ext F;by_cases h:F∈R
      · rw [(types F h).2.1,Finset.mem_union]
        have bad : F∈C → F∉P := fun c => Finset.disjoint_left.mp dis c
        tauto
      · exact iff_of_false (fun z=> h (within _ z)) (fun z=>h ((Finset.union_subset PR CR) z))
    have h2 : H 2=R\(P∪C) := by
      ext F;by_cases h:F∈R
      · rw [(types F h).2.2,Finset.mem_sdiff,Finset.mem_union];simp [h]
      · exact iff_of_false (fun z=>h (within _ z)) (fun z=>h (Finset.mem_sdiff.mp z).1)
    change (H 0).card=0 ∧ (H 1).card=6 ∧ (H 2).card=3*n-6
    simp [h0,h1,h2,Finset.card_sdiff_of_subset (Finset.union_subset PR CR),
      Finset.card_union_of_disjoint dis.symm,pp,cc,rp]
end
end NanoconeSectors
#print axioms NanoconeSectors.histogram
