import PhaseWalk
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconeRotation NanoconeCore NanoconePlanarCut NanoconeRimChords NanoconeRimOffsets NanoconeSectors NanoconeParity NanoconeDevelopment Equiv Finset
noncomputable section
theorem phase_cells {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g)
    {a} (ha:a∈outside v.1.out.val) (fwd:Bool)
    (word:boundaryWord v.1.out.val a=if fwd then boundary n else (boundary n).reverse)
    (r:Fin n) (mark:good v.1.out.val (cubicAt a fwd 0 r)):
    let M:=v.1.out.val
    ∃P:Face M→Point, ∃b:Fin M.size→ZMod 2,∃i:Fin M.size→ZMod 3,
      (∀d,¬outerVertex M d → b (M.turn d)=b d ∧ i (M.turn d)=i d+1) ∧
      (∀d∈innerMark M,b (M.flip d)=b d+1 ∧ i (M.flip d)=i d) ∧
      (∀d,¬outerVertex M d → P (incidentFace M d)-P (incidentFace M (M.flip d))=latticeVec (b d) (i d)) ∧
      ∀o:Point,∀down:Bool,(((interiorVertices M).filter fun V=>tripleCenter P o down V=(1,1)).card:ℤ)=phaseCount n r.val o down :=by
  classical
  let M:=v.1.out.val
  let s j u:=spokeEnd M (atCubic a fwd n j u)
  obtain ⟨P,b,i,tt,rr,dd,origin,axis⟩:=normal_chart hn rot v (s 0 0)
  let x j u:=P (incidentFace M (s j u))
  let w j u:=-latticeVec (b (s j u)) (i (s j u))
  obtain ⟨r',at_mark,steps⟩:=physical_vectors hn rot v ha fwd word P b i tt rr dd
  obtain ⟨h,cf,ct,ord,ne⟩:=NanoconeMarkedRotation.fixed_class_lift hn rot v
  obtain ⟨_,_,uq⟩:=unique_offset hn v.1.out.property cf ct ord ne ha fwd word
  have eqn:r'=r:=(uq r' (by simpa [cubicAt,phaseIndex] using at_mark)).trans (uq r (by simpa [cubicAt,phaseIndex] using mark)).symm
  subst r'
  have link (j:ℕ):x (j+1) 0=x j n ∧ w (j+1) 0=w j n:=by
    dsimp only [x,w,s];rw [end_side hn];exact ⟨rfl,rfl⟩
  have ref:=normalized_rim r x w steps link origin axis
  refine ⟨P,b,i,tt,rr,dd,fun o down=>?_⟩
  rw [cell_count hn rot v P b i tt dd o down,scheduled hn rot v ha fwd word]
  unfold phaseCount
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro u _
  rw [←ref _ _ u.isLt.le,←ref _ _ u.isLt]
  obtain ⟨_,deg⟩:=global_phase hn rot v ha fwd word
  let d:=cubicAt a fwd j.val u
  have cu:d∈NanoconeRimStarts.cubic M:=mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.pow_right⟩,(deg j.val (phaseIndex fwd u)).1.mpr ⟨_,rfl⟩⟩
  have edge:=dd _ (end_off hn rot v (mem_image_of_mem (spokeEnd M) cu))
  have next:= (steps j.val u).1
  change x j.val (u.val+1)=x j.val u.val+w j.val u.val at next
  rw [next]
  dsimp only [x,w,s,crossing,dartCross]
  rw [at_cubic,← edge]
  have z (a b:Point): a+ -(a-b)=b:=by abel
  rw [z]
end
end NanoconeFlow
#print axioms NanoconeFlow.phase_cells
