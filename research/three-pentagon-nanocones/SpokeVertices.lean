import AlignedColor
namespace NanoconeParity
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCore NanoconeCurvature NanoconeRimStarts NanoconeRimChords NanoconeInnerShell NanoconeRotation NanoconeRimEdges NanoconeSectors Finset Equiv
open private three_names from Curvature
noncomputable section

def ends (M:MapData) := (cubic M).image (spokeEnd M)
def receivers (M:MapData) := (ends M).image (vertex M)
private theorem end_inj (M:MapData) : Function.Injective (spokeEnd M) :=
  M.flip.injective.comp M.turn.injective
theorem end_off {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g)
    {d} (hd:d∈ends v.1.out.val) : ¬outerVertex v.1.out.val d := by
  obtain ⟨j,hj,rfl⟩:=mem_image.mp hd
  obtain ⟨k,_,_,_,_,_,_,off⟩:=walk hn rot v j hj
  have o:=off 0 (Nat.zero_le _)
  have e:¬outerVertex v.1.out.val (entry v.1.out.val j):=by simpa [entry] using o
  rintro ⟨x,xo,s⟩
  exact e ⟨x,xo,s.apply_right⟩

/-- Each repetition among spoke-end vertices charges a distinct empty sector,
even when three spokes share an interior vertex. -/
theorem receiver_bound {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g) :
    let M:=v.1.out.val
    3*n ≤ (receivers M).card+((rimFaces M).filter (fun F=>(F∩innerDarts M).card=0)).card := by
  classical
  let M:=v.1.out.val
  let E:=ends M
  let C:=cubic M
  let bad:=C.filter (fun d=>entry M d∈E)
  let good:=C\bad
  let hp:=v.1.out.property
  let zero:=(rimFaces M).filter (fun F=>(F∩innerDarts M).card=0)
  have facesInj : Set.InjOn (faceAcross M) (C:Set _) := by
    apply card_image_iff.mp
    rw [actual_rim_image hn hp,cubic_count hp]
    exact (NanoconeFixedShell.marked hn rot v).2.1
  have bad_bound:bad.card≤zero.card := by
    rw [←card_image_of_injOn (f:=faceAcross M) (facesInj.mono (filter_subset .. : bad⊆C))]
    apply card_le_card
    intro F hf
    obtain ⟨d,hd,rfl⟩:=mem_image.mp hf
    obtain ⟨dc,db⟩:=mem_filter.mp hd
    have rf: faceAcross M d∈rimFaces M:=(actual_rim_image hn hp) ▸ mem_image_of_mem _ dc
    refine mem_filter.mpr ⟨rf,?_⟩
    obtain ⟨e,ec,ee⟩:=mem_image.mp db
    obtain ⟨sets,cnt⟩:=face_side hn rot v d dc
    change (faceAcross M d∩innerDarts M).card=(faceAcross M d).card-((contacts M (faceAcross M d)).card+2) at cnt
    by_contra nz
    have pos:0<(faceAcross M d).card-((contacts M (faceAcross M d)).card+2):=by omega
    have start: entry M d∈faceAcross M d∩innerDarts M := by
      rw [sets];exact mem_image.mpr ⟨0,mem_range.mpr pos,by simp only [pow_zero,Perm.one_apply]; rfl⟩
    have quiet:¬outerVertex M (M.flip (entry M d)):=(mem_filter.mp (mem_inter.mp start).2).2.2
    have atRim:outerVertex M (M.turn e):=⟨e,(mem_filter.mp ec).1,Perm.SameCycle.rfl.apply_right⟩
    change M.flip (M.turn e)=entry M d at ee
    exact quiet (by rw [←ee,(hp.1 _).1];exact atRim)
  let f (d:Fin M.size) :=vertex M (spokeEnd M d)
  have good_bound:good.card≤(receivers M).card:=by
    have inj:Set.InjOn f (good:Set _):=by
      intro d hd e he eqn
      obtain ⟨dc,db⟩:=mem_sdiff.mp hd
      obtain ⟨ec,eb⟩:=mem_sdiff.mp he
      have dE:spokeEnd M d∈E:=mem_image_of_mem _ dc
      have eE:spokeEnd M e∈E:=mem_image_of_mem _ ec
      have dn:entry M d∉E:=fun bad=>db (mem_filter.mpr ⟨dc,bad⟩)
      have en:entry M e∉E:=fun bad=>eb (mem_filter.mpr ⟨ec,bad⟩)
      have deg:=cubic_inside hp (end_off hn rot v dE)
      obtain ⟨_,_,_,cube,names⟩:=three_names M.turn (spokeEnd M d) rfl deg
      have eo:spokeEnd M e∈orbit M.turn (spokeEnd M d):=by
        change spokeEnd M e∈(f d).val
        rw [eqn]
        exact own _ _
      rw [names] at eo
      simp only [mem_insert,mem_singleton] at eo
      rcases eo with a|a|a
      · exact (end_inj M a).symm
      · exact (dn (by change M.turn (spokeEnd M d)∈E;rw [←a];exact eE)).elim
      · have h:entry M e=spokeEnd M d:=by rw [entry_eq,a,cube]
        exact (en (h ▸ dE)).elim
    rw [←card_image_of_injOn (f:=f) inj]
    apply card_le_card
    rintro _ hy
    obtain ⟨d,hd,rfl⟩:=mem_image.mp hy
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_sdiff.mp hd).1)
  have ca:C.card=3*n:=cubic_count hp
  have partition:good.card=C.card-bad.card:=card_sdiff_of_subset (filter_subset ..)
  change 3*n≤(receivers M).card+zero.card
  omega

end
end NanoconeParity
#print axioms NanoconeParity.receiver_bound
