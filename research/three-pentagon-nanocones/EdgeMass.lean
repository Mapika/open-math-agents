import AlignedColor
namespace NanoconeParity
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCore NanoconeCurvature NanoconeRimStarts NanoconeRimChords NanoconeInnerShell NanoconeRotation NanoconeRimEdges NanoconeSectors Finset Equiv
open private near from CorePerimeter
open private coreSub from CoreRank
noncomputable section
/-- All marked darts split into the central-facing rim walks and six darts for
each hexagonal face of the core. -/
theorem inner_mass {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g) :
    let M:=v.1.out.val
    (innerMark M).card=6*(n-1)+6*(core M).card := by
  classical
  let M:=v.1.out.val
  let hp:=v.1.out.property
  let S:=core M
  have dis : Disjoint (innerDarts M) (darts S) := by
    apply disjoint_left.mpr;intro x xr xs
    obtain ⟨F,rf,xf⟩:=mem_biUnion.mp (mem_filter.mp xr).1
    have ownF:=NanoconeEar.face_of_mem (mem_erase.mp (mem_filter.mp rf).1).2 xf
    change orbit (face M) x=F at ownF
    exact (mem_sdiff.mp ((in_darts (coreSub M) x).mp xs)).2 (ownF.symm ▸ rf)
  have un : innerMark M=innerDarts M∪darts S := by
    ext x;simp only [mem_union];constructor
    · intro m
      let F:=orbit (face M) x
      have occ:x∈F:=own _ x
      have non:F≠outside M:=fun e=>(mem_filter.mp m).2.1 ⟨x,e ▸ occ,Perm.SameCycle.rfl⟩
      have inf:F∈inside M:=mem_erase.mpr ⟨non,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
      by_cases rim:F∈rimFaces M
      · exact Or.inl (mem_filter.mpr ⟨mem_biUnion.mpr ⟨F,rim,occ⟩,(mem_filter.mp m).2⟩)
      · exact Or.inr (mem_biUnion.mpr ⟨F,mem_sdiff.mpr ⟨inf,rim⟩,occ⟩)
    · rintro (h|h)
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨mem_univ _,near hp h⟩
  have fs:(S:Set (Finset (Fin M.size))).PairwiseDisjoint id:=by
    intro F hf G hg neq;apply disjoint_left.mpr
    intro x xf xg
    exact neq ((NanoconeEar.face_of_mem (mem_erase.mp (coreSub M hf)).2 xf).symm.trans
      (NanoconeEar.face_of_mem (mem_erase.mp (coreSub M hg)).2 xg))
  obtain ⟨h,cf,ct,ord,ne⟩:=NanoconeMarkedRotation.fixed_class_lift hn rot v
  have sz (F) (mem:F∈S) : F.card=6:=by
    have insideF:=coreSub M mem
    apply (hp.2.2.2.2.2.2.2.2.2.1 F insideF).resolve_left
    intro five;apply (mem_sdiff.mp mem).2
    exact mem_filter.mpr ⟨insideF,every_pentagon_on_rim hp cf ct (preserves_outside hn hp cf ct) ord ne F
      (mem_filter.mpr ⟨insideF,five⟩)⟩
  have c:(darts S).card=6*S.card:=by
    change (S.biUnion id).card=_
    rw [card_biUnion fs]
    simp only [id_eq]
    rw [sum_congr rfl (g:=fun _=>6) (fun F f => sz F f)]
    simp [Nat.mul_comm]
  change (innerMark M).card=_
  rw [un,card_union_of_disjoint dis,c,inner_card hn rot v]
end
end NanoconeParity
#print axioms NanoconeParity.inner_mass
