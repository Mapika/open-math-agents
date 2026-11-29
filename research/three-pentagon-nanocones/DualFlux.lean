import DualFlow
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCore NanoconeParity NanoconeRimChords NanoconeDevelopment Finset Equiv
open private mark_flip from AlignedColor
open private near from CorePerimeter
open private paired_sum from PlaneFlow
noncomputable section
variable {K : Type} [Field K]

/-- An assignment with zero sum at each interior vertex gives face
differences on each edge incident to the interior, including spokes. -/
theorem dual_develop {M w} (hp:IsPatch w M) (a:Fin M.size→K)
    (anti:∀ (d) (_hd:kept M d),a (M.flip d)= -a d)
    (closed:∀ V∈interiorVertices M,∑ d∈V.val,a d=0) :
    ∃ p:Face M→K, ∀ (d) (_hd:kept M d),a d=p (incidentFace M d)-p (incidentFace M (M.flip d)) := by
  classical
  let t (d:Fin M.size) : K:=if kept M d then a d else 0
  have flip (d) : t (M.flip d) = -t d := by
    by_cases h:kept M d
    · simp [t,h,(swap_kept hp d).mpr h,anti d h]
    · have hh : ¬kept M (M.flip d):=fun q=>h ((swap_kept hp d).mp q)
      simp [t,h,hh]
  have pot:=dual_integrate hp (fun e:DualEdge M=>a e.val.val)
  obtain ⟨p,hp'⟩:=pot (by
    intro f hf
    let G (d:Fin M.size):K:=f (vertex M d)*t d
    have vface (V:Vertex M) {d:Fin M.size} (hd:d∈V.val):orbit M.turn d=V.val:=by
      obtain ⟨x,_,eqn⟩:=mem_image.mp V.property
      rw [←eqn] at hd ⊢
      exact NanoconeEar.sameOrb M.turn (mem_filter.mp hd).2.symm
    have zero:∑d,G d=0:=by
      rw [←sum_fiberwise univ (vertex M) G]
      apply sum_eq_zero
      intro F _
      have eqs:univ.filter (fun d=>vertex M d=F)=F.val:=by
        ext d
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨fun h=>h ▸ NanoconeInnerShell.own _ _,fun h=>Subtype.ext (vface F h)⟩
      have gh : (∑ d∈F.val,G d) = f F*∑d∈F.val,t d:=by
        rw [mul_sum]
        apply sum_congr rfl
        intro d hd
        have eqn:vertex M d=F:=Subtype.ext (vface F hd)
        simp only [G,eqn]
      rw [eqs,gh]
      by_cases deep:F∈interiorVertices M
      · have patch:∀ d∈F.val,t d=a d:=by
          intro d hd
          have vtx:vertex M d=F:=Subtype.ext (vface F hd)
          have mark:kept M d:=Or.inl (fun h=>(mem_sdiff.mp deep).2 (vtx ▸ (vertex_outer d).mpr h))
          exact if_pos mark
        rw [sum_congr rfl patch,closed F deep,mul_zero]
      · rw [hf F (by by_contra no;exact deep (mem_sdiff.mpr ⟨mem_univ _,no⟩)),zero_mul]
    rw [←paired_sum hp G] at zero
    rw [←Fintype.sum_subtype_add_sum_subtype (fun e:Edge M=>kept M e.val)] at zero
    have yes (e:DualEdge M) : G e.val.val+G (M.flip e.val.val)=
        (f (vertex M e.val.val)-f (vertex M (M.flip e.val.val)))*a e.val.val:=by
      dsimp only [G];rw [flip,show t e.val.val=a e.val.val from if_pos e.property];ring
    have no (e:{e:Edge M // ¬kept M e.val}):G e.val.val+G (M.flip e.val.val)=0:=by
      dsimp only [G];rw [flip,show t e.val.val=0 from if_neg e.property];ring
    simpa only [yes,no,sum_const_zero,add_zero] using zero)
  refine ⟨p,fun d h=>?_⟩
  rcases lt_or_gt_of_ne (hp.1 d).2.symm with lt|gt
  · exact hp' ⟨⟨d,lt⟩,h⟩
  · have lt:M.flip d<M.flip (M.flip d):=(hp.1 d).1.symm ▸ gt
    have hh:=hp' ⟨⟨M.flip d,lt⟩,(swap_kept hp d).mpr h⟩
    change a (M.flip d)=p (incidentFace M (M.flip d))-p (incidentFace M (M.flip (M.flip d))) at hh
    rw [(hp.1 d).1,anti d h] at hh
    linear_combination -hh
end
end NanoconeFlow
#print axioms NanoconeFlow.dual_develop
