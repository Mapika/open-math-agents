import Frontier

namespace NanoconeCore
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCurvature NanoconeRimChords Finset Equiv
open private grad dot dot_nondegenerate from PlanarCut

noncomputable section

/-- For a nonempty finite vertex set the graph difference map kills constants.
If every cycle of its edges is supplied by face boundaries, then the Euler
characteristic of the selected complex is at least one. -/
theorem rank_bound {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
    (o : V) (s t : E → V) (b : (F → Bit) →ₗ[Bit] (E → Bit))
    (fill : ∀ c:E → Bit, (∀ u:V → Bit, ∑ i, (u (s i)-u (t i))*c i=0) → ∃ f, b f=c) :
    Fintype.card E+1 ≤ Fintype.card V+Fintype.card F := by
  classical
  let G:=grad s t
  let A:=LinearMap.range G
  have sub : (dot E).orthogonal A ≤ LinearMap.range b := by
    intro c hc
    exact fill c (fun u=>hc (G u) ⟨u,rfl⟩)
  let one : LinearMap.ker G:=⟨fun _=>1,by ext e;exact sub_self _⟩
  have nd : one≠0 := by
    intro eqn
    have h:=congrFun (congrArg Subtype.val eqn) o
    exact one_ne_zero h
  have kr:=Module.finrank_pos_iff_exists_ne_zero (R:=Bit) (M:=LinearMap.ker G) |>.mpr ⟨one,nd⟩
  have h₁:=G.finrank_range_add_finrank_ker
  have h₂:=Submodule.finrank_mono sub
  rw [LinearMap.BilinForm.finrank_orthogonal (dot_nondegenerate _) A,Module.finrank_pi] at h₂
  have h₃:=LinearMap.finrank_range_le b
  rw [Module.finrank_pi] at h₁ h₃
  change Fintype.card E - Module.finrank Bit (LinearMap.range G) ≤ _ at h₂
  omega

def core (M : MapData) := inside M \ rimFaces M

private theorem coreSub (M : MapData) : core M ⊆ inside M := sdiff_subset

private theorem source_mem {M : MapData} {S:Faces M} (sub:S⊆inside M) {d : Fin M.size}
    (hs : d∈darts S) : (vertex M d).val∈vertices M S ∧ (vertex M (M.flip d)).val∈vertices M S := by
  have mem (e) (h:e∈darts S) : (vertex M e).val∈vertices M S :=
    mem_filter.mpr ⟨(vertex M e).property, card_pos.mpr ⟨e,mem_inter.mpr ⟨NanoconeInnerShell.own _ _,h⟩⟩⟩
  have step : face M d∈darts S := by
    rw [in_darts sub] at hs ⊢
    have same := NanoconeEar.sameOrb _ (Equiv.Perm.SameCycle.rfl.apply_right : (face M).SameCycle d (face M d))
    rwa [←same]
  have eqn : (vertex M (face M d)).val=(vertex M (M.flip d)).val :=
    (NanoconeEar.sameOrb _ (Perm.SameCycle.rfl.apply_right : M.turn.SameCycle (M.flip d) (M.turn (M.flip d)))).symm
  exact ⟨mem _ hs, eqn ▸ mem _ step⟩

abbrev LocalEdge {M : MapData} (S:Faces M) := {e : Edge M // e.val ∈ edges M S}
abbrev LocalVertex {M : MapData} (S:Faces M) := {v : Vertex M // v.val ∈ vertices M S}
private theorem valid_edge {M w} (hp:IsPatch w M) {S:Faces M} (e:Edge M) :
    e.val∈edges M S ↔ e.val∈darts S ∨ M.flip e.val∈darts S := by
  constructor
  · intro H
    obtain ⟨d,hd,eqn⟩:=mem_image.mp H
    change min d (M.flip d)=e.val at eqn
    rcases min_choice d (M.flip d) with h|h
    · exact Or.inl ((h.symm.trans eqn) ▸ hd)
    · have eqm:M.flip d=e.val:=h.symm.trans eqn
      have eq':d=M.flip e.val:=by rw [←eqm,(hp.1 _).1]
      exact Or.inr (eq' ▸ hd)
  · rintro (h|h)
    · exact mem_image.mpr ⟨e.val,h,min_eq_left e.property.le⟩
    · exact mem_image.mpr ⟨M.flip e.val,h,by simp [edgeID,(hp.1 _).1,min_eq_right e.property.le]⟩

private theorem both {M w} (hp:IsPatch w M) {S:Faces M} (sub:S⊆inside M) (e:LocalEdge S) :
    (vertex M e.val.val).val∈vertices M S ∧ (vertex M (M.flip e.val.val)).val∈vertices M S := by
  rcases (valid_edge hp e.val).mp e.property with h|h
  · exact source_mem sub h
  · obtain ⟨b,a⟩:=source_mem sub h
    exact ⟨by simpa [(hp.1 _).1] using a,b⟩

private def faceVal {M} (S:Faces M) (u:S → Bit) (f:Face M) : Bit :=
  if h:f.val∈S then u ⟨f.val,h⟩ else 0

private def perimeterMap {M} (S:Faces M) : (S → Bit) →ₗ[Bit] (LocalEdge S → Bit) where
  toFun u e := faceVal S u (incidentFace M e.val.val)-faceVal S u (incidentFace M (M.flip e.val.val))
  map_add' a b := by ext e; dsimp [faceVal];split_ifs <;> ring
  map_smul' a b := by ext e; dsimp [faceVal];split_ifs <;> simp [mul_sub]

/-- Every rim face meets the exterior across an edge not belonging to the core.
Thus a face potential with zero boundary outside the selected edges has the
same value on the entire complementary face set. -/
private theorem exterior_value {M w} (hp:IsPatch w M) (u:Face M → Bit)
    (quiet : ∀ e:Edge M, e.val∉edges M (core M) →
      u (incidentFace M e.val)=u (incidentFace M (M.flip e.val))) :
    ∀ f:Face M, f.val∉core M → u f=u (incidentFace M M.root) := by
  classical
  intro f nf
  have same {d} (a:(incidentFace M d).val∉core M) (b:(incidentFace M (M.flip d)).val∉core M) :
      u (incidentFace M d)=u (incidentFace M (M.flip d)) := by
    have no1 : d∉darts (core M):=fun h=>a ((in_darts (coreSub M) d).mp h)
    have no2 : M.flip d∉darts (core M):=fun h=>b ((in_darts (coreSub M) _).mp h)
    rcases lt_or_gt_of_ne (hp.1 d).2.symm with lt|gt
    · let e:Edge M:=⟨d,lt⟩
      exact quiet e (fun h=>((valid_edge hp e).mp h).elim no1 no2)
    · let e:Edge M:=⟨M.flip d,(hp.1 d).1.symm ▸ gt⟩
      have nd : e.val∉edges M (core M) := by
        rw [valid_edge hp];simp only [e,(hp.1 _).1];tauto
      simpa [e,(hp.1 _).1] using (quiet e nd).symm
  by_cases outer:f.val=outside M
  · exact congrArg u (Subtype.ext outer)
  have inF : f.val∈inside M := mem_erase.mpr ⟨outer,f.property⟩
  have rf : f.val∈rimFaces M := by_contra fun non=>nf (mem_sdiff.mpr ⟨inF,non⟩)
  obtain ⟨d,od,fd⟩:=(mem_filter.mp rf).2
  have lo : incidentFace M d=incidentFace M M.root :=
    Subtype.ext (NanoconeEar.sameOrb _ (mem_filter.mp od).2.symm)
  have hi : incidentFace M (M.flip d)=f:=Subtype.ext (NanoconeEar.face_of_mem f.property fd)
  have NO : (incidentFace M d).val∉core M := by
    rw [lo];exact fun h=>(mem_erase.mp (coreSub M h)).1 rfl
  have q:=same NO (hi.symm ▸ nf)
  rwa [lo,hi,eq_comm] at q

private theorem edge_card {M w} (hp:IsPatch w M) (S:Faces M) :
    Fintype.card (LocalEdge S)=(edges M S).card := by
  let eqv:LocalEdge S ≃ ↥(edges M S):=
    { toFun:=fun e=>⟨e.val.val,e.property⟩
      invFun:=fun e=>⟨⟨e.val,by
        obtain ⟨z,_,hz⟩:=mem_image.mp e.property
        rw [←hz,edgeID]
        rcases lt_or_gt_of_ne (hp.1 z).2.symm with lt|gt
        · rwa [min_eq_left lt.le]
        · rwa [min_eq_right gt.le,(hp.1 _).1]⟩,e.property⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  simpa using Fintype.card_congr eqv

private theorem vertex_card (M) (S:Faces M) :
    Fintype.card (LocalVertex S)=(vertices M S).card := by
  let eqv:LocalVertex S ≃ ↥(vertices M S):=
    { toFun:=fun v=>⟨v.val.val,v.property⟩
      invFun:=fun v=>⟨⟨v.val,(mem_filter.mp v.property).1⟩,v.property⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  simpa using Fintype.card_congr eqv

theorem core_euler {M w} (hp:IsPatch w M) (nonempty:(core M).Nonempty) :
    (edges M (core M)).card+1 ≤ (vertices M (core M)).card+(core M).card := by
  classical
  let S:=core M
  let s (e:LocalEdge S) : LocalVertex S := ⟨vertex M e.val.val,(both hp (coreSub M) e).1⟩
  let t (e:LocalEdge S) : LocalVertex S := ⟨vertex M (M.flip e.val.val),(both hp (coreSub M) e).2⟩
  obtain ⟨F,hF⟩:=nonempty
  obtain ⟨d,_,eqn⟩:=mem_image.mp (mem_erase.mp (coreSub M hF)).2
  have memd:d∈darts S:= (in_darts (coreSub M) _).mpr (eqn.symm ▸ hF)
  let o:LocalVertex S:=⟨vertex M d,(source_mem (coreSub M) memd).1⟩
  rw [←edge_card hp,←vertex_card,←Fintype.card_coe]
  apply rank_bound o s t (perimeterMap S)
  intro c even
  let z (e:Edge M):Bit := if h:e.val∈edges M S then c ⟨e,h⟩ else 0
  have global (u:Vertex M → Bit) : ∑ e:Edge M, vgrad M u e*z e=0 := by
    have vv:=even (fun v=>u v.val)
    change (∑ e:LocalEdge S, (u (vertex M e.val.val)-u (vertex M (M.flip e.val.val)))*c e)=0 at vv
    rw [←Fintype.sum_subtype_add_sum_subtype (fun e:Edge M=>e.val∈edges M S)]
    have zero (e:{e:Edge M // ¬e.val∈edges M S}) : z e.val=0 := dif_neg e.property
    have yes (e:LocalEdge S) : z e.val=c e := dif_pos e.property
    simp only [yes,zero,mul_zero,Finset.sum_const_zero,add_zero]
    exact vv
  obtain ⟨u,hu⟩:=face_coloring hp z global
  let extval := u (incidentFace M M.root)
  have ext (f:Face M) (nf:f.val∉S) : u f=extval := by
    apply exterior_value hp u _ f nf
    intro e he
    change e.val∉edges M S at he
    have q:=hu e
    rw [show z e=0 by simp [z,he],eq_comm,sub_eq_zero] at q
    exact q
  let v (F:S) : Bit := u ⟨F.val,(mem_erase.mp (coreSub M F.property)).2⟩-extval
  have value (f:Face M) : faceVal S v f=u f-extval := by
    by_cases h:f.val∈S
    · simp [faceVal,h,v]
    · simp [faceVal,h,ext f h]
  refine ⟨v,?_⟩
  funext e
  change faceVal S v (incidentFace M e.val.val)-faceVal S v (incidentFace M (M.flip e.val.val))=c e
  rw [value,value,sub_sub_sub_cancel_right]
  have q:=hu e.val;simpa [z,e.property] using q.symm
end
end NanoconeCore
#print axioms NanoconeCore.core_euler
