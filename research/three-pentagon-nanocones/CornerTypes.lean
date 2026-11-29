import Sides
/-! The three long rim contacts are either all pentagonal or all hexagonal. -/
namespace NanoconeSectors
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts NanoconeRimChords NanoconeRimEdges NanoconeInnerShell Equiv
open private count_run from RimEdges
open private contact_interval from Contacts
noncomputable section
theorem face_data {g : Perm (Fin 3)} {n} (hn : 0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g)
    (F) (hf:F∈rimFaces v.1.out.val) :
    let M:=v.1.out.val
    ((contacts M F).card=2 ∨ (contacts M F).card=3) ∧
    (F ∩ innerDarts M).card=F.card-((contacts M F).card+2) := by
  classical
  let M:=v.1.out.val
  have hp:=v.1.out.property
  have I := (Finset.mem_filter.mp hf).1
  have H := (Finset.mem_erase.mp I).2
  obtain ⟨d,st,un⟩ := (NanoconeFixedShell.marked hn rot v).2.2.2.2 F hf
  have hd : d∈cubic M := Finset.mem_filter.mpr ⟨st.1,st.2.1⟩
  obtain ⟨k,kg,stop,between⟩ := next_cubic hn hp hd
  have len := count_run st.1 (m:=k) (by rw [outside_length hp];omega)
    (contact_interval hp H st un k (by omega) between stop)
  have eqn : faceAcross M d=F := NanoconeEar.face_of_mem H st.2.2
  exact ⟨len ▸ kg,eqn ▸ (face_side hn rot v d hd).2⟩

theorem corner_types {g : Perm (Fin 3)} {n} (hn : 0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g) :
    let M:=v.1.out.val
    let C:=(rimFaces M).filter fun F=>(contacts M F).card=3
    C.card=3 ∧ (C=pentagons M ∨ Disjoint C (pentagons M)) := by
  classical
  let M:=v.1.out.val
  let R:=rimFaces M
  let C:=R.filter fun F=>(contacts M F).card=3
  let O:=outside M
  have hp : IsPatch (boundary n) M:=v.1.out.property
  have hfsize := (NanoconeFixedShell.marked hn rot v).2.1
  change R.card=3*n at hfsize
  have rmap : (O:Set _).MapsTo (faceAcross M) R := by
    intro d hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩,d,hd,own _ _⟩
    exact fun eqn=>flip_not_outside hp hd (eqn ▸ own (face M) (M.flip d))
  have mass := Finset.card_eq_sum_card_fiberwise rmap
  have counts (F) (hF:F∈R) : O.filter (fun d=>faceAcross M d=F)=contacts M F := by
    change O.filter _ = O.filter _
    apply Finset.filter_congr
    intro d _
    constructor
    · rintro rfl;exact own _ _
    · exact NanoconeEar.face_of_mem (Finset.mem_erase.mp (Finset.mem_filter.mp hF).1).2
  have S : ∑ F∈R,(O.filter fun d=>faceAcross M d=F).card =
      ∑ F∈R,(2+(if (contacts M F).card=3 then 1 else 0)) := by
    apply Finset.sum_congr rfl;intro F hF
    rw [counts F hF];have E := (face_data hn rot v F hF).1
    change (contacts M F).card=2 ∨ (contacts M F).card=3 at E
    split <;> omega
  rw [S,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_boole] at mass
  have outlen : O.card=3*(2*n+1) := outside_length hp
  have cc : C.card=3 := by change O.card=R.card • 2+C.card at mass;simp [hfsize] at mass;omega
  refine ⟨cc,?_⟩
  by_cases nt : Disjoint C (pentagons M)
  · exact Or.inr nt
  left;obtain ⟨F,hC,hP⟩ := Finset.not_disjoint_iff.mp nt
  obtain ⟨h,cf,ct,ord,ne⟩ := NanoconeMarkedRotation.fixed_class_lift hn rot v
  have co := preserves_outside hn hp cf ct
  have comm (x) : h (M.flip x)=M.flip (h x) := DFunLike.congr_fun cf.eq x
  have image (G : Finset (Fin M.size)) : (contacts M G).image h=contacts M (G.image h) := by
    ext y;constructor
    · intro H
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp H
      obtain ⟨ox,ix⟩:=Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨co ▸ Finset.mem_image_of_mem h ox,comm x ▸ Finset.mem_image_of_mem h ix⟩
    · intro H
      obtain ⟨oy,iy⟩:=Finset.mem_filter.mp H
      obtain ⟨x,ox,rfl⟩:=Finset.mem_image.mp (co.symm ▸ oy)
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨ox,
        by rw [←comm] at iy;simpa using iy⟩,rfl⟩
  have invariant (G : Finset (Fin M.size)) : (contacts M (G.image h)).card=(contacts M G).card := by
    rw [←image,Finset.card_image_of_injective _ h.injective]
  have all (G) (HG:G∈pentagons M) : G∈C := by
    have ir := every_pentagon_on_rim hp cf ct co ord ne G HG
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp HG).1,ir⟩,?_⟩
    rw [single_pentagon_orbit hp cf ct co ord ne hP] at HG
    simp only [Finset.mem_insert,Finset.mem_singleton] at HG
    have D := (Finset.mem_filter.mp hC).2
    rcases HG with rfl|rfl|rfl <;> simp only [invariant,D]
  exact (Finset.eq_of_subset_of_card_le all (by rw [cc];exact hp.2.2.2.2.2.2.2.2.2.2.1.ge)).symm
end
end NanoconeSectors
#print axioms NanoconeSectors.corner_types
