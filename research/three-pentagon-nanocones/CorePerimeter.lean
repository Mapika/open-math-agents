import CoreRank
namespace NanoconeCore
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCurvature NanoconeRimChords NanoconeInnerShell NanoconeSectors Finset Equiv
open private coreSub from CoreRank
open private count_level_sum double_size from Curvature
noncomputable section
def exposed {M} (S:Faces M) := darts S \ double S

theorem exposed_count {M w} (hp:IsPatch w M) {S:Faces M} (sub:S⊆inside M) :
    (exposed S).card=countLevel M S 1 + countLevel M S 2 := by
  have a:=count_level_sum (S:=S) hp
  have b:=double_size sub hp
  have c:double S⊆darts S:=filter_subset ..
  change (darts S \ double S).card=_
  rw [card_sdiff_of_subset c];omega

theorem face_step {M} {S:Faces M} (sub:S⊆inside M) {x} (h:x∈darts S) : face M x∈darts S := by
  rw [in_darts sub] at h ⊢
  have eqn:=NanoconeEar.sameOrb _ (Perm.SameCycle.rfl.apply_right : (face M).SameCycle x (face M x))
  rwa [←eqn]

private theorem near {M w} (hp:IsPatch w M) {x} (hx:x∈darts (core M)) :
    ¬outerVertex M x ∧ ¬outerVertex M (M.flip x) := by
  classical
  have first (d) (hd:d∈darts (core M)) : ¬outerVertex M d := by
    intro v
    have inf: orbit (face M) d∈core M:=(in_darts (coreSub M) _).mp hd
    have nr:orbit (face M) d∉rimFaces M:=(mem_sdiff.mp inf).2
    have oo : d∉outside M:=fun h=>not_outer (coreSub M) h hd
    have fo : M.flip d∉outside M:=fun h=>nr (mem_filter.mpr ⟨(coreSub M) inf,_,h,(hp.1 _).1.symm ▸ own _ _⟩)
    obtain ⟨a,ha,deg,eqn⟩:=spoke_at_vertex hp v oo fo
    have eq' : face M (M.flip a)=d:=by rw [eqn];simp [face,Perm.mul_apply,(hp.1 _).1]
    have ac : (face M).SameCycle d (M.flip a) := eq' ▸ Perm.SameCycle.rfl.apply_left
    exact nr (mem_filter.mpr ⟨(coreSub M) inf,_,ha,mem_filter.mpr ⟨mem_univ _,ac⟩⟩)
  refine ⟨first _ hx,?_⟩
  rintro ⟨a,oa,h⟩
  exact first _ (face_step (coreSub M) hx) ⟨a,oa,h.apply_right⟩

private theorem rim_iff {M} {d : Fin M.size} (dout:d∉outside M) :
    orbit (face M) d∈rimFaces M ↔ d∉darts (core M) := by
  have ins : orbit (face M) d∈inside M :=
    mem_erase.mpr ⟨fun e=>dout (e ▸ own _ _),mem_image.mpr ⟨d,mem_univ _,rfl⟩⟩
  rw [in_darts (coreSub M)]
  simp [core,ins]

private theorem reverse_inner {M w} (hp:IsPatch w M) {y} (hy:y∈exposed (core M)) :
    M.flip y∈innerDarts M := by
  classical
  obtain ⟨hd,hn⟩:=mem_sdiff.mp hy
  have notf:M.flip y∉darts (core M):=fun h=>hn (mem_filter.mpr ⟨hd,h⟩)
  have ⟨s,t⟩:=near hp hd
  have rf := (rim_iff (d:=M.flip y) (fun o=>t ⟨_,o,Perm.SameCycle.rfl⟩)).mpr notf
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,rf,own _ _⟩,t,(hp.1 y).1.symm ▸ s⟩

private theorem reverse_exposed {M w} (hp:IsPatch w M) {x} (hx:x∈innerDarts M)
    (edge:({x,M.flip x}:Finset _)∈frontier M) : M.flip x∈exposed (core M) := by
  classical
  have nr:=(frontier_face hp x hx).mp edge
  obtain ⟨r,s,t⟩:=mem_filter.mp hx
  have hd : M.flip x∈darts (core M) := by
    by_contra bad
    exact nr ((rim_iff (d:=M.flip x) (fun o=>t ⟨_,o,Perm.SameCycle.rfl⟩)).mpr bad)
  have nr' : x∉darts (core M) := by
    obtain ⟨F,rf,xf⟩:=mem_biUnion.mp r
    have eqn : orbit (face M) x=F:=NanoconeEar.face_of_mem (mem_erase.mp (mem_filter.mp rf).1).2 xf
    exact (rim_iff (d:=x) (fun o=>s ⟨_,o,Perm.SameCycle.rfl⟩)).mp (eqn.symm ▸ rf)
  exact mem_sdiff.mpr ⟨hd,fun a=>nr' (by simpa [(hp.1 x).1] using (mem_filter.mp a).2)⟩

/-- Count the shell/core interface from its core orientation. -/
theorem exposed_frontier {M w} (hp:IsPatch w M) : (exposed (core M)).card=(frontier M).card := by
  classical
  let E:=exposed (core M)
  let label (x:Fin M.size):Finset (Fin M.size):={x,M.flip x}
  have iden : E.image label = frontier M := by
    apply Finset.Subset.antisymm
    · intro e he;obtain ⟨y,hy,rfl⟩:=mem_image.mp he
      have a:=reverse_inner hp hy
      have nr:orbit (face M) y∉rimFaces M:=(mem_sdiff.mp ((in_darts (coreSub M) _).mp (mem_sdiff.mp hy).1)).2
      have g:=(frontier_face hp (M.flip y) a).mpr (by simpa [(hp.1 _).1] using nr)
      simpa [label,(hp.1 _).1,Finset.pair_comm] using g
    · intro e he
      obtain ⟨x,hx,rfl⟩:=mem_image.mp (mem_sdiff.mp he).1
      refine mem_image.mpr ⟨M.flip x,reverse_exposed hp hx he,?_⟩
      simp [label,(hp.1 _).1,Finset.pair_comm]
  have inj : Set.InjOn label E := by
    intro x hx y hy eqn
    have m:x∈label y:=eqn ▸ mem_insert_self _ _
    rcases mem_insert.mp m with e|e
    · exact e
    · have eq':x=M.flip y:=mem_singleton.mp e
      have z:M.flip y∈darts (core M):=eq' ▸ (mem_sdiff.mp hx).1
      exact False.elim ((mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,z⟩))
  rw [←iden,Finset.card_image_of_injOn inj]

end
end NanoconeCore
#print axioms NanoconeCore.exposed_frontier
