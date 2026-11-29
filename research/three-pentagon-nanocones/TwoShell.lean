import SingleCore
namespace NanoconeSectors
open private middle from SingleCore
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts NanoconeRimChords NanoconeInnerShell Equiv
noncomputable section

/-- The shell at side two leaves either no bounded face or exactly one hexagon.
The six actual inner darts reversed form the entire latter face. -/
theorem two_fillings {g : Perm (Fin 3)} (rot:g*g≠1) (v:ConeCount.Symmetric.fixed 2 g) :
    let M:=v.1.out.val
    let R:=rimFaces M
    let G:=(innerDarts M).image M.flip
    ((∃ F∈R, (F∩innerDarts M).card=0) ∧ inside M=R) ∨
    ((∀ F∈R, (F∩innerDarts M).card=1) ∧ G∉R ∧ G.card=6 ∧ inside M=insert G R) := by
  classical
  let M:=v.1.out.val
  let R:=rimFaces M
  let G:=(innerDarts M).image M.flip
  by_cases q:∃ F∈R, (F∩innerDarts M).card=0
  · obtain ⟨F,rf,emp⟩:=q
    exact Or.inl ⟨⟨F,rf,emp⟩,two_no_core rot v rf emp⟩
  have ne : ∀ F∈R, (F∩innerDarts M).card≠0 := fun F rf z=>q ⟨F,rf,z⟩
  obtain ⟨ins,out,six⟩:=hex_core rot v ne
  refine Or.inr ⟨middle rot v ne,out,six,?_⟩
  have hp:=v.1.out.property
  apply face_cover hp (insert G R) (Finset.subset_insert ..)
    (Finset.insert_subset ins (fun F rf=>(Finset.mem_filter.mp rf).1))
  · intro x hx
    exact Finset.mem_biUnion.mpr ⟨G,Finset.mem_insert_self ..,Finset.mem_image_of_mem _ hx⟩
  · intro F hf nr x hx
    have e:= (Finset.mem_insert.mp hf).resolve_right nr
    subst F
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hx
    rw [(hp.1 _).1]
    obtain ⟨S,sR,ds⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp hd).1
    exact Finset.mem_biUnion.mpr ⟨S,Finset.mem_insert_of_mem sR,ds⟩
end
end NanoconeSectors
#print axioms NanoconeSectors.two_fillings
