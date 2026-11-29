import Ribbon
/-! Exact set of inward-facing darts contributed by each rim face. -/
namespace NanoconeSectors
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts NanoconeRimChords NanoconeInnerShell NanoconeRimEdges Equiv
open private count_run from RimEdges
open private contact_interval from Contacts
noncomputable section
theorem face_side {g : Perm (Fin 3)} {n} (hn : 0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g)
    (d : Fin v.1.out.val.size) (hd:d∈cubic v.1.out.val) :
    let M:=v.1.out.val
    let F:=faceAcross M d
    let L:=F.card-((contacts M F).card+2)
    F ∩ innerDarts M = (Finset.range L).image (fun j=>(face M^j) (face M (M.turn d))) ∧
    (F ∩ innerDarts M).card=L := by
  classical
  let M:=v.1.out.val
  let f:=face M
  let F:=faceAcross M d
  let p:=M.turn d
  let x:=f p
  have hp : IsPatch (boundary n) M:=v.1.out.property
  obtain ⟨k,gap,stop,between,sz,_,last,off⟩ := walk hn rot v d hd
  have RF : F∈rimFaces M := by rw [←actual_rim_image hn hp];exact Finset.mem_image_of_mem _ hd
  have IN := (Finset.mem_filter.mp RF).1
  have hf := (Finset.mem_erase.mp IN).2
  have SD : starts M F d := ⟨(Finset.mem_filter.mp hd).1,(Finset.mem_filter.mp hd).2,own _ _⟩
  obtain ⟨a,_,uq⟩ := (NanoconeFixedShell.marked hn rot v).2.2.2.2 F RF
  have un (e) (h:starts M F e) : e=d := (uq e h).trans (uq d SD).symm
  have length := count_run SD.1 (m:=k) (by rw [outside_length hp];omega)
    (contact_interval hp hf SD un k (by omega) between stop)
  let ell:=F.card-(k+2)
  change (f^ell) x=M.flip (M.turn ((f^k) d)) at last
  change ∀ j ≤ ell, ¬outerVertex M ((f^j) x) at off
  change F.card=5 ∨ F.card=6 at sz
  have small : ell+(k+2)=F.card := by dsimp [ell];omega
  have p_eq : f (M.flip d)=p := by simp [f,p,face,Perm.mul_apply,(hp.1 _).1]
  have mp : p∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,p_eq ▸ Perm.SameCycle.rfl.apply_right⟩
  have mx : x∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp mp).2.apply_right⟩
  have cy : f.IsCycleOn F := NanoconeEar.cyclic f _
  have out (j : ℕ) : (f^j) d∈outside M :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp SD.1).2.pow_right⟩
  have inverse {i j} (hi:i<k) (eqn : i+1+j+1=F.card) : (f^j) x=M.flip ((f^i) d) := by
    apply (f^(i+1)).injective
    rw [reverse_prefix hp between i hi]
    calc
      (f^(i+1)) ((f^j) x)=(f^(i+1+j+1)) p := by simp [x,pow_add,Perm.mul_apply]
      _ = p := eqn ▸ cy.pow_card_apply mp
  have image : F∩innerDarts M=(Finset.range ell).image (fun j=>(f^j) x) := by
    ext t
    constructor
    · intro H
      obtain ⟨hF,deep⟩ := Finset.mem_inter.mp H
      obtain ⟨j,hj,rfl⟩ := cy.exists_pow_eq mx hF
      have good := (Finset.mem_filter.mp deep).2
      change ¬outerVertex M ((f^j) x) ∧ ¬outerVertex M (M.flip ((f^j) x)) at good
      by_cases early : j<ell
      · exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr early,rfl⟩
      exfalso
      by_cases at_end : j=ell
      · rw [at_end,last,(hp.1 _).1] at good
        exact good.2 ⟨_,out k,Perm.SameCycle.rfl.apply_right⟩
      by_cases final : j+1=F.card
      · have E : (f^j) x=p := by
          change (f^j) (f p)=p
          rw [←Perm.mul_apply,←pow_succ,final];exact cy.pow_card_apply mp
        rw [E] at good
        exact good.1 ⟨d,SD.1,Perm.SameCycle.rfl.apply_right⟩
      · let i:=F.card-j-2
        have I := inverse (i:=i) (j:=j) (by dsimp [i];omega) (by dsimp [i];omega)
        rw [I,(hp.1 _).1] at good
        exact good.2 ⟨_,out i,Perm.SameCycle.rfl⟩
    · intro H
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp H
      have lt := Finset.mem_range.mp hj
      have hF : (f^j) x∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp mx).2.pow_right⟩
      refine Finset.mem_inter.mpr ⟨hF,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨F,RF,hF⟩,off j lt.le,?_⟩⟩
      rintro ⟨b,hb,outer⟩
      apply off (j+1) (by omega)
      refine ⟨b,hb,?_⟩
      simpa [pow_succ',Perm.mul_apply,f,face] using outer.apply_right
  change F∩innerDarts M=_ ∧ _ = _
  rw [length]
  refine ⟨image,?_⟩
  rw [image,Finset.card_image_of_injOn,Finset.card_range]
  intro i hi j hj E
  exact ((cy.pow_apply_eq_pow_apply mx).1 E).eq_of_lt_of_lt
    (by have := Finset.mem_range.mp hi;omega) (by have := Finset.mem_range.mp hj;omega)
end
end NanoconeSectors
#print axioms NanoconeSectors.face_side
