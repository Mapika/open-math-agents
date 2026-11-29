import PlaneFlow
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCore NanoconeParity NanoconeRimChords Finset Equiv
open private mark_flip from AlignedColor
noncomputable section
variable {K : Type}

abbrev InsideEdge (M : MapData) := {e : Edge M // e.val ∈ innerMark M}

private theorem flat_exterior {M w} (hp:IsPatch w M) (u:Face M→K)
    (quiet:∀ e:Edge M, e.val∉innerMark M →
      u (incidentFace M e.val)=u (incidentFace M (M.flip e.val))) (f:Face M) (nf:f.val∉core M) :
    u f=u (incidentFace M M.root) := by
  classical
  by_cases outer:f.val=outside M
  · exact congrArg u (Subtype.ext outer)
  have inF:f.val∈inside M:=mem_erase.mpr ⟨outer,f.property⟩
  have rf:f.val∈rimFaces M:=by_contra fun non=>nf (mem_sdiff.mpr ⟨inF,non⟩)
  obtain ⟨d,od,fd⟩:=(mem_filter.mp rf).2
  have hi:incidentFace M (M.flip d)=f:=Subtype.ext (NanoconeEar.face_of_mem f.property fd)
  have lo:incidentFace M d=incidentFace M M.root:=Subtype.ext (NanoconeEar.sameOrb _ (mem_filter.mp od).2.symm)
  have no:d∉innerMark M:=fun h=>(mem_filter.mp h).2.1 ⟨d,od,Perm.SameCycle.rfl⟩
  rw [←hi,←lo]
  rcases lt_or_gt_of_ne (hp.1 d).2.symm with h|h
  · exact (quiet ⟨d,h⟩ no).symm
  · have lt:M.flip d<M.flip (M.flip d):=(hp.1 d).1.symm ▸ h
    simpa [(hp.1 d).1] using quiet ⟨M.flip d,lt⟩ (fun z=>no ((mark_flip hp d).mpr z))

variable [Field K]

/-- Zero circulation against every combination of just the deep faces suffices
for a potential on the graph of all physical interior-to-interior edges. -/

theorem integrate {M w} (hp:IsPatch w M) (a:InsideEdge M→K)
    (closed:∀ f:Face M→K, (∀ F:Face M,F.val∉core M → f F=0) →
      ∑ e:InsideEdge M, (f (incidentFace M e.val.val)-f (incidentFace M (M.flip e.val.val)))*a e=0) :
    ∃ p:Vertex M→K, ∀ e:InsideEdge M, a e=p (vertex M e.val.val)-p (vertex M (M.flip e.val.val)) := by
  classical
  let G:=grad K (fun e:InsideEdge M=>vertex M e.val.val) (fun e=>vertex M (M.flip e.val.val))
  let B:=dot K (InsideEdge M)
  let V:=LinearMap.range G
  have symm:B.IsRefl:=fun x y h=>by change dotProduct y x=0; rw [dotProduct_comm];exact h
  have mem:a∈B.orthogonal (B.orthogonal V):=by
    intro c hc
    let Z (e:Edge M):K:=if h:e.val∈innerMark M then c ⟨e,h⟩ else 0
    have glob (p:Vertex M→K) : ∑e:Edge M,NanoconeFlow.vgrad K M p e*Z e=0:=by
      rw [←Fintype.sum_subtype_add_sum_subtype (fun e:Edge M=>e.val∈innerMark M)]
      have notsel (e:{e:Edge M // e.val∉innerMark M}):Z e.val=0:=dif_neg e.property
      have yes (e:InsideEdge M):Z e.val=c e:=dif_pos e.property
      simp only [yes,notsel,mul_zero,sum_const_zero,add_zero]
      exact hc (G p) ⟨p,rfl⟩
    obtain ⟨u,hu⟩:=NanoconeFlow.face_coloring hp Z glob
    let base:=u (incidentFace M M.root)
    have get (f:Face M) (h:f.val∉core M):u f=base:=by
      apply flat_exterior hp u _ f h
      intro e h
      have he:=hu e
      rwa [show Z e=0 from dif_neg h,eq_comm,sub_eq_zero] at he
    have v:=closed (fun F=>u F-base) (fun F h=>sub_eq_zero.mpr (get F h))
    simp only [sub_sub_sub_cancel_right] at v
    change ∑e:InsideEdge M,c e*a e=0
    convert v using 1
    apply sum_congr rfl
    intro e _
    rw [←hu e.val,show Z e.val=c e from dif_pos e.property]
  rw [show B.orthogonal (B.orthogonal V)=V from LinearMap.BilinForm.orthogonal_orthogonal (dot_nondegenerate (K:=K) _) symm V] at mem
  obtain ⟨p,hp⟩:=mem
  exact ⟨p,fun e=>(congrFun hp e).symm⟩

end
end NanoconeFlow
#print axioms NanoconeFlow.integrate
