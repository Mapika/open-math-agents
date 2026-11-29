import FrameMod
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCore NanoconeParity NanoconeRimChords NanoconeDevelopment Equiv Finset
open private orbit_same from PlanarCut
open private paired_sum from PlaneFlow
noncomputable section
variable {K:Type} [Field K]

private theorem vertex_potential {M w} (hp:IsPatch w M) (u:Edge M→K)
    (h:∀f:Face M→K,∑e:Edge M,NanoconeFlow.fgrad K M f e * u e=0):
    ∃v:Vertex M→K,∀e:Edge M,u e=v (vertex M e.val)-v (vertex M (M.flip e.val)):=by
  classical
  let B:=dot K (Edge M)
  let V:=LinearMap.range (NanoconeFlow.vgrad K M)
  have symm:B.IsRefl:=fun x y h=>by change dotProduct y x=0;rw [dotProduct_comm];exact h
  have mem:u∈B.orthogonal (B.orthogonal V):=by
    intro x hx
    obtain ⟨f,hf⟩:=NanoconeFlow.face_coloring hp x (fun v=>hx _ ⟨v,rfl⟩)
    change ∑e:Edge M,x e * u e=0
    simp_rw [hf];exact h f
  rw [show B.orthogonal (B.orthogonal V)=V from LinearMap.BilinForm.orthogonal_orthogonal (dot_nondegenerate (K:=K) _) symm V] at mem
  obtain ⟨p,ep⟩:=mem
  exact ⟨p,fun e=>(congrFun ep e).symm⟩

def kept (M:MapData) (d:Fin M.size) : Prop := ¬outerVertex M d ∨ ¬outerVertex M (M.flip d)
abbrev DualEdge (M:MapData):= {e:Edge M // kept M e.val}
noncomputable instance (M:MapData) : DecidablePred (fun e:Edge M=>kept M e.val):=Classical.decPred _
theorem swap_kept {M w} (hp:IsPatch w M) (d):kept M (M.flip d) ↔ kept M d:=by simp [kept,(hp.1 d).1,or_comm]

omit [Field K] in
private theorem constant_rim {M w} (hp:IsPatch w M) (p:Vertex M→K)
    (still:∀e:Edge M, ¬kept M e.val → p (vertex M e.val)=p (vertex M (M.flip e.val))) :
    ∀ V∈exteriorVertices M,p V=p (vertex M M.root) := by
  rintro V hi
  obtain ⟨d,hd,rfl⟩:=mem_image.mp hi
  have step e (he:e∈outside M): p (vertex M (face M e))=p (vertex M e):=by
    have fe:face M e∈outside M:=mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.apply_right⟩
    have vn:vertex M (face M e)=vertex M (M.flip e):=orbit_same _ Perm.SameCycle.rfl.apply_left
    have notk:¬kept M e:=not_or.mpr ⟨fun bad=>bad ⟨e,he,Perm.SameCycle.rfl⟩,fun bad=>bad ⟨face M e,fe,Perm.SameCycle.rfl.apply_left⟩⟩
    rw [vn]
    rcases lt_or_gt_of_ne (hp.1 e).2.symm with lt|gt
    · exact (still ⟨e,lt⟩ notk).symm
    · simpa [(hp.1 _).1] using still ⟨M.flip e,(hp.1 _).1.symm ▸ gt⟩ (fun h=>notk ((swap_kept hp e).mp h))
  obtain ⟨j,rfl⟩:=(mem_filter.mp hd).2.exists_nat_pow_eq
  clear hd hi
  induction j with
  | zero=>simp
  | succ j ih=>
    rw [pow_succ',Perm.mul_apply]
    exact (step _ (mem_filter.mpr ⟨mem_univ _,⟨(j:ℤ),by simp⟩⟩)).trans ih

theorem dual_integrate {M w} (hp:IsPatch w M) (a:DualEdge M→K)
    (closed:∀f:Vertex M→K,(∀v∈exteriorVertices M,f v=0) →
      ∑e:DualEdge M,(f (vertex M e.val.val)-f (vertex M (M.flip e.val.val)))*a e=0):
    ∃p:Face M→K,∀e:DualEdge M,a e=p (incidentFace M e.val.val)-p (incidentFace M (M.flip e.val.val)):=by
  classical
  let G:=grad K (fun e:DualEdge M=>incidentFace M e.val.val) (fun e=>incidentFace M (M.flip e.val.val))
  let B:=dot K (DualEdge M)
  let V:=LinearMap.range G
  have symm:B.IsRefl:=fun x y h=>by change dotProduct y x=0;rw [dotProduct_comm];exact h
  have mem:a∈B.orthogonal (B.orthogonal V):=by
    intro c hc
    let Z (e:Edge M):K:=if h:kept M e.val then c ⟨e,h⟩ else 0
    have glob (p:Face M→K) : ∑e:Edge M,NanoconeFlow.fgrad K M p e*Z e=0:=by
      rw [←Fintype.sum_subtype_add_sum_subtype (fun e:Edge M=>kept M e.val)]
      have notsel (e:{e:Edge M // ¬kept M e.val}):Z e.val=0:=dif_neg e.property
      have yes (e:DualEdge M):Z e.val=c e:=dif_pos e.property
      simp only [yes,notsel,mul_zero,sum_const_zero,add_zero]
      exact hc (G p) ⟨p,rfl⟩
    obtain ⟨u,hu⟩:=vertex_potential hp Z glob
    let base:=u (vertex M M.root)
    have get (f:Vertex M) (h:f∈exteriorVertices M):u f=base:=by
      apply constant_rim hp u _ f h
      intro e h
      have he:=hu e
      rwa [show Z e=0 from dif_neg h,eq_comm,sub_eq_zero] at he
    have v:=closed (fun F=>u F-base) (fun F h=>sub_eq_zero.mpr (get F h))
    simp only [sub_sub_sub_cancel_right] at v
    change ∑e:DualEdge M,c e*a e=0
    convert v using 1
    apply sum_congr rfl
    intro e _
    rw [←hu e.val,show Z e.val=c e from dif_pos e.property]
  rw [show B.orthogonal (B.orthogonal V)=V from LinearMap.BilinForm.orthogonal_orthogonal (dot_nondegenerate (K:=K) _) symm V] at mem
  obtain ⟨p,ev⟩:=mem
  exact ⟨p,fun e=>(congrFun ev e).symm⟩
end
end NanoconeFlow
#print axioms NanoconeFlow.dual_integrate
