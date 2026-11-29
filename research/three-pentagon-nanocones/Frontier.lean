import TwoShell
namespace NanoconeSectors
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts NanoconeRimChords NanoconeInnerShell Equiv
open private deep_image moves_edge from DoubleEdges
open private triple_image from Rotation
open private doubled_sub from EdgeCount
noncomputable section

/-- Distinct interior shell edges whose other incident face lies outside the shell. -/
def frontier (M : MapData) := innerEdges M \ doubledEdges M

private theorem double_pair {M : MapData} {x} (hx:x∈innerDarts M) :
    ({x,M.flip x}:Finset _)∈doubledEdges M ↔ M.flip x∈innerDarts M := by
  constructor
  · intro b
    obtain ⟨y,hy,e⟩:=Finset.mem_image.mp b
    have op:M.flip x∈({y,M.flip y}:Finset _) := e.symm ▸ (by simp)
    rcases Finset.mem_insert.mp op with eqn|eqn
    · exact eqn.symm ▸ (Finset.mem_filter.mp hy).1
    · exact (Finset.mem_singleton.mp eqn).symm ▸ (Finset.mem_filter.mp hy).2
  · exact fun hy=>Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨hx,hy⟩,rfl⟩

theorem frontier_face {M w} (hp:IsPatch w M) (x) (hx:x∈innerDarts M) :
    ({x,M.flip x}:Finset _) ∈ frontier M ↔ orbit (face M) (M.flip x)∉rimFaces M := by
  classical
  have he:({x,M.flip x}:Finset _)∈innerEdges M:=Finset.mem_image.mpr ⟨_,hx,rfl⟩
  have equivalent : M.flip x∈innerDarts M ↔ orbit (face M) (M.flip x)∈rimFaces M := by
    constructor
    · intro h
      obtain ⟨F,rf,df⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
      change (NanoconePlanarCut.incidentFace M (M.flip x)).val∈rimFaces M
      rw [NanoconeEar.face_of_mem (Finset.mem_erase.mp (Finset.mem_filter.mp rf).1).2 df];exact rf
    · intro h
      obtain ⟨_,s,t⟩:=Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,h,own _ _⟩,t,by simpa [(hp.1 _).1] using s⟩
  simp [frontier,he,double_pair hx,equivalent]

theorem frontier_zero {M w} (hp:IsPatch w M) :
    (frontier M).card=0 ↔ inside M=rimFaces M := by
  classical
  rw [Finset.card_eq_zero,frontier,Finset.sdiff_eq_empty_iff_subset,no_core_iff hp]
  constructor
  · intro H x hx
    exact (double_pair hx).mp (H (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
  · intro H e he
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp he
    exact (double_pair hx).mpr (H x hx)

theorem double_div_three {g : Perm (Fin 3)} {n} (hn : 0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g) :
    3 ∣ (doubledEdges v.1.out.val).card := by
  classical
  let M:=v.1.out.val
  let S:=doubledEdges M
  have hp:IsPatch (boundary n) M:=v.1.out.property
  obtain ⟨h,cf,ct,ord,ne⟩:=NanoconeMarkedRotation.fixed_class_lift hn rot v
  have co:=preserves_outside hn hp cf ct
  let f : Perm (Finset (Fin M.size)) := Equiv.finsetCongr h
  have val (e:Finset (Fin M.size)) : f e=e.image h:=by simp [f,Finset.map_eq_image]
  have grow (e:Finset (Fin M.size)) (H:e∈S) : f e∈S := by
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp H
    obtain ⟨hx,hy⟩:=Finset.mem_filter.mp hx
    have eqn:h (M.flip x)=M.flip (h x):=DFunLike.congr_fun cf.eq x
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨deep_image cf ct co hx,eqn ▸ deep_image cf ct co hy⟩,by simp [val,eqn]⟩
  have orbit3 (e:Finset (Fin M.size)):f (f (f e))=e := by simpa only [val] using triple_image ord e
  let u:=f.subtypePerm (fun e=>(⟨fun H=>orbit3 e ▸ grow _ (grow _ H),grow e⟩ : f e∈S ↔ e∈S))
  by_contra bad
  have no:¬3∣Fintype.card S:=by simpa [S,M] using bad
  have third : u^3^1=1 := by apply Equiv.ext;intro e;apply Subtype.ext;exact orbit3 e.val
  obtain ⟨e,fix⟩:=Perm.exists_fixed_point_of_prime no third
  have imageFixed:e.val.image h=e.val:=(val e.val).symm.trans (congrArg Subtype.val fix)
  obtain ⟨z,_,eqn⟩:=Finset.mem_image.mp e.property
  have size : e.val.card=2:=by rw [←eqn];simp [Finset.card_insert_of_notMem,(hp.1 z).2.symm]
  exact moves_edge hp cf ct ord ne e.val size imageFixed

theorem frontier_length {g : Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g) :
    let M:=v.1.out.val
    (frontier M).card+2*(doubledEdges M).card=6*(n-1) ∧ 6∣(frontier M).card ∧
      (inside M≠rimFaces M → 6≤(frontier M).card) := by
  let M:=v.1.out.val
  have l:=edge_count v.1.out.property
  rw [inner_card hn rot v] at l
  have s := Finset.card_le_card (doubled_sub M)
  have fr : (frontier M).card=(innerEdges M).card-(doubledEdges M).card:=Finset.card_sdiff_of_subset (doubled_sub M)
  have z:=frontier_zero v.1.out.property
  obtain ⟨k,hk⟩:=double_div_three hn rot v
  change (innerEdges M).card+(doubledEdges M).card=_ at l
  change (doubledEdges M).card=3*k at hk
  change (frontier M).card=0 ↔ _ at z
  change (frontier M).card+2*(doubledEdges M).card=_ ∧ _ ∧ _
  have total:(frontier M).card+2*(doubledEdges M).card=6*(n-1):=by omega
  have div:6∣(frontier M).card:=by exact ⟨n-1-k,by omega⟩
  refine ⟨total,div,?_⟩
  change inside M≠rimFaces M → 6≤(frontier M).card
  intro ne
  have nz : (frontier M).card≠0:=fun h=>ne (z.mp h)
  obtain ⟨j,hj⟩:=div
  omega
end
end NanoconeSectors
#print axioms NanoconeSectors.frontier_face
#print axioms NanoconeSectors.frontier_length
