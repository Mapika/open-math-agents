import InteriorFlow
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCore NanoconeParity NanoconeRimChords Finset Equiv
open private mark_flip from AlignedColor
open private near from CorePerimeter
open private paired_sum from PlaneFlow
noncomputable section
variable {K : Type} [Field K]

/-- A signed dart assignment with zero sum on each deep face gives actual
vertex differences on every interior edge, without any constraint around rim faces. -/
theorem develop {M w} (hp:IsPatch w M) (a:Fin M.size→K)
    (anti:∀ d∈innerMark M,a (M.flip d)= -a d)
    (closed:∀ F∈core M,∑ d∈F,a d=0) :
    ∃ p:Vertex M→K, ∀ d∈innerMark M,a d=p (vertex M d)-p (vertex M (M.flip d)) := by
  classical
  let t (d:Fin M.size) : K:=if d∈innerMark M then a d else 0
  have flip (d) : t (M.flip d) = -t d := by
    by_cases h:d∈innerMark M
    · simp [t,h,(mark_flip hp d).mp h,anti d h]
    · have hh : M.flip d∉innerMark M:=fun q=>h ((mark_flip hp d).mpr q)
      simp [t,h,hh]
  have pot:=integrate hp (fun e:InsideEdge M=>a e.val.val)
  obtain ⟨p,hp'⟩:=pot (by
    intro f hf
    let G (d:Fin M.size):K:=f (incidentFace M d)*t d
    have zero:∑d,G d=0:=by
      rw [←sum_fiberwise univ (incidentFace M) G]
      apply sum_eq_zero
      intro F _
      have eqs:univ.filter (fun d=>incidentFace M d=F)=F.val:=by
        ext d
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨fun h=>h ▸ NanoconeInnerShell.own _ _,fun h=>Subtype.ext (NanoconeEar.face_of_mem F.property h)⟩
      have gh : (∑ d∈F.val,G d) = f F*∑d∈F.val,t d:=by
        rw [mul_sum]
        apply sum_congr rfl
        intro d hd
        have eqn:incidentFace M d=F:=Subtype.ext (NanoconeEar.face_of_mem F.property hd)
        simp only [G,eqn]
      rw [eqs,gh]
      by_cases deep:F.val∈core M
      · have patch:∀ d∈F.val,t d=a d:=by
          intro d hd
          have hd': d∈NanoconeCurvature.darts (core M):=mem_biUnion.mpr ⟨F.val,deep,hd⟩
          have mark:d∈innerMark M:=mem_filter.mpr ⟨mem_univ _,near hp hd'⟩
          exact if_pos mark
        rw [sum_congr rfl patch,closed F.val deep,mul_zero]
      · rw [hf F deep,zero_mul]
    rw [←paired_sum hp G] at zero
    rw [←Fintype.sum_subtype_add_sum_subtype (fun e:Edge M=>e.val∈innerMark M)] at zero
    have yes (e:InsideEdge M) : G e.val.val+G (M.flip e.val.val)=
        (f (incidentFace M e.val.val)-f (incidentFace M (M.flip e.val.val)))*a e.val.val:=by
      dsimp only [G];rw [flip,show t e.val.val=a e.val.val from if_pos e.property];ring
    have no (e:{e:Edge M // e.val∉innerMark M}):G e.val.val+G (M.flip e.val.val)=0:=by
      dsimp only [G];rw [flip,show t e.val.val=0 from if_neg e.property];ring
    simpa only [yes,no,sum_const_zero,add_zero] using zero)
  refine ⟨p,fun d h=>?_⟩
  rcases lt_or_gt_of_ne (hp.1 d).2.symm with lt|gt
  · exact hp' ⟨⟨d,lt⟩,h⟩
  · have lt:M.flip d<M.flip (M.flip d):=(hp.1 d).1.symm ▸ gt
    have hh:=hp' ⟨⟨M.flip d,lt⟩,(mark_flip hp d).mp h⟩
    change a (M.flip d)=p (vertex M (M.flip d))-p (vertex M (M.flip (M.flip d))) at hh
    rw [(hp.1 d).1,anti d h] at hh
    linear_combination -hh
end
end NanoconeFlow
#print axioms NanoconeFlow.develop
