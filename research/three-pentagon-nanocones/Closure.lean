import EdgeCount
namespace NanoconeSectors
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts NanoconeRimChords NanoconeInnerShell Equiv
open private same_face from InnerDarts
noncomputable section

/-- Additional faces complete the shell as soon as they close all reverse
darts from its inner sides, and their own reverse darts stay in the selection. -/
theorem face_cover {M w} (hp:IsPatch w M) (R : Finset (Finset (Fin M.size)))
    (rim : rimFaces M ⊆ R) (sub : R ⊆ inside M)
    (closed : ∀ x ∈ innerDarts M, M.flip x ∈ R.biUnion id)
    (other : ∀ F ∈ R, F ∉ rimFaces M → ∀ x∈F, M.flip x∈R.biUnion id) :
    inside M=R := by
  classical
  let T:=R.biUnion id
  let O:=outside M
  let A:=O.image M.flip
  let B:=(cubic M).image M.turn
  let C:=B.image M.flip
  have orbit_of_rim {x} (hx : x∈O) : orbit (face M) (M.flip x)∈R := by
    apply rim
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩,x,hx,own _ _⟩
    intro eqn;exact flip_not_outside hp hx (eqn ▸ own (face M) (M.flip x))
  have addA : A⊆T := by
    intro y hy;obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_biUnion.mpr ⟨_,orbit_of_rim hx,own _ _⟩
  have faceIn {x y} (hx : x∈T) (same : (face M).SameCycle x y) : y∈T := by
    obtain ⟨F,hF,inF⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨F,hF,same_face (Finset.mem_erase.mp (sub hF)).2 inF same⟩
  have addB : B⊆T := by
    intro y hy;obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hy
    have s : M.flip d∈T := addA (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hd).1)
    have E : face M (M.flip d)=M.turn d := by simp [face,Perm.mul_apply,(hp.1 _).1]
    exact faceIn s (E ▸ Perm.SameCycle.rfl.apply_right)
  have addC : C⊆T := by
    intro y hy;obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy;obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    have dd := (Finset.mem_filter.mp hd).2
    have e := (NanoconeEar.cyclic M.turn d).pow_card_apply (own M.turn d)
    change (M.turn^degree M d) d=d at e
    rw [dd] at e
    have e3 : M.turn (M.turn (M.turn d))=d := e
    have pre : M.flip ((face M).symm d)=M.turn (M.turn d) := by
      apply M.turn.injective
      exact ((face M).apply_symm_apply d).trans e3.symm
    have rim : (face M).symm d∈O := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.symm_apply_right⟩
    have val := addA (Finset.mem_image_of_mem _ rim)
    rw [pre] at val
    apply faceIn val
    have step : face M (M.flip (M.turn d))=M.turn (M.turn d) := by simp [face,Perm.mul_apply,(hp.1 _).1]
    rw [←step];exact Perm.SameCycle.rfl.apply_left
  let D:=O∪T
  have rim_end (x : Fin M.size) (near : outerVertex M x) :
      x∈D ∧ M.flip x∈D := by
    by_cases h : x∈O
    · exact ⟨Finset.mem_union_left _ h, Finset.mem_union_right _ (addA (Finset.mem_image_of_mem _ h))⟩
    by_cases hr : M.flip x ∈ O
    · exact ⟨Finset.mem_union_right _ (addA (Finset.mem_image.mpr ⟨_,hr,(hp.1 _).1⟩)),Finset.mem_union_left _ hr⟩
    obtain ⟨d,od,dd,rfl⟩:=spoke_at_vertex hp near h hr
    have inB : M.turn d∈B:=Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨od,dd⟩)
    exact ⟨Finset.mem_union_right _ (addB inB), Finset.mem_union_right _ (addC (Finset.mem_image_of_mem _ inB))⟩
  have flipClosed {z} (hz:z∈D) : M.flip z∈D := by
    rcases Finset.mem_union.mp hz with ho|ht
    · exact Finset.mem_union_right _ (addA (Finset.mem_image_of_mem _ ho))
    · by_cases s : outerVertex M z
      · exact (rim_end z s).2
      by_cases t : outerVertex M (M.flip z)
      · exact (rim_end _ t).1
      apply Finset.mem_union_right
      obtain ⟨F,rf,zF⟩:=Finset.mem_biUnion.mp ht
      by_cases r:F∈rimFaces M
      · exact closed z (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨F,r,zF⟩,s,t⟩)
      · exact other F rf r z zF
  have faceClosed {z} (hz:z∈D) : face M z∈D := by
    rcases Finset.mem_union.mp hz with o|t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp o).2.apply_right⟩)
    · exact Finset.mem_union_right _ (faceIn t Perm.SameCycle.rfl.apply_right)
  have turnClosed {z} (hz:z∈D) : M.turn z∈D := by simpa [face,Perm.mul_apply,(hp.1 z).1] using faceClosed (flipClosed hz)
  have full : D=Finset.univ := by
    apply Finset.eq_univ_of_forall;intro z
    induction hp.2.2.2.1 M.root z with
    | refl => exact Finset.mem_union_left _ (own _ _)
    | tail _ s ih =>
      rcases s with r|rfl
      · obtain ⟨i,rfl⟩ := r.exists_nat_pow_eq;clear r
        induction i with
        | zero => simpa using ih
        | succ i rec => rw [pow_succ',Perm.mul_apply];exact turnClosed rec
      · exact flipClosed ih
  have ir : inside M=R := by
    apply Finset.Subset.antisymm _ sub;intro F hF
    obtain ⟨ne,hF'⟩ := Finset.mem_erase.mp hF
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hF'
    have hx : x∈D := full ▸ Finset.mem_univ _
    rcases Finset.mem_union.mp hx with ox|xr
    · exact False.elim (ne (NanoconeEar.sameOrb _ (Finset.mem_filter.mp ox).2.symm))
    · obtain ⟨G,hG,xG⟩ := Finset.mem_biUnion.mp xr
      change (NanoconePlanarCut.incidentFace M x).val∈R
      rw [NanoconeEar.face_of_mem (Finset.mem_erase.mp (sub hG)).2 xG];exact hG
  exact ir

/-- Closure under reversal of the retained inner darts is exactly the condition
that the rim already contains every bounded face of the physical patch. -/
theorem no_core_iff {M w} (hp:IsPatch w M) :
    inside M=rimFaces M ↔ ∀ x ∈ innerDarts M, M.flip x ∈ innerDarts M := by
  classical
  let R:=rimFaces M
  let T:=R.biUnion id
  let O:=outside M
  let A:=O.image M.flip
  let B:=(cubic M).image M.turn
  let C:=B.image M.flip
  have sub : R ⊆ inside M := fun F hF => (Finset.mem_filter.mp hF).1
  constructor
  · intro same x hx
    obtain ⟨_,s,t⟩:=Finset.mem_filter.mp hx
    have hT : orbit (face M) (M.flip x) ∈ R := by
      change _ ∈ rimFaces M
      rw [←same]
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
      intro e
      exact t ⟨M.flip x,e ▸ own _ _,Perm.SameCycle.rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,hT,own _ _⟩,t,by simpa [(hp.1 _).1] using s⟩
  intro closed
  apply face_cover hp (rimFaces M) (fun _ h=>h) sub (fun x hx=>(Finset.mem_filter.mp (closed x hx)).1)
  exact fun _ h nh=>False.elim (nh h)

theorem two_no_core {g : Perm (Fin 3)} (rot:g*g≠1) (v:ConeCount.Symmetric.fixed 2 g)
    {F} (rF:F∈rimFaces v.1.out.val) (empty : (F ∩ innerDarts v.1.out.val).card=0) :
    inside v.1.out.val=rimFaces v.1.out.val := by
  classical
  let M:=v.1.out.val
  have hp:=v.1.out.property
  apply (no_core_iff hp).mpr
  intro x hx
  have einf : ({x,M.flip x}:Finset _) ∈ innerEdges M := Finset.mem_image.mpr ⟨_,hx,rfl⟩
  rw [(pinched_two rot v rF empty).1] at einf
  obtain ⟨y,hy,eqn⟩:=Finset.mem_image.mp einf
  have either : M.flip x=y ∨ M.flip x=M.flip y := by
    have b : M.flip x ∈ ({y,M.flip y}:Finset _) := eqn.symm ▸ (by simp)
    simpa using b
  rcases either with a|a
  · exact a.symm ▸ (Finset.mem_filter.mp hy).1
  · exact a.symm ▸ (Finset.mem_filter.mp hy).2
end
end NanoconeSectors
#print axioms NanoconeSectors.no_core_iff
#print axioms NanoconeSectors.two_no_core
