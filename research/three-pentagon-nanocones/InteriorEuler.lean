import EdgeMass
namespace NanoconeDevelopment
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCore NanoconeCurvature NanoconeRimStarts NanoconeRimChords NanoconeInnerShell NanoconeRotation NanoconeRimEdges NanoconeSectors Finset Equiv
open private area from Curvature
noncomputable section
def exteriorVertices (M:MapData) := (outside M).image (vertex M)
def interiorVertices (M:MapData) := (univ:Finset (Vertex M))\exteriorVertices M
theorem vertex_outer {M:MapData} (d) : vertex M d∈exteriorVertices M ↔ outerVertex M d := by
  constructor
  · intro H;obtain ⟨a,ha,e⟩:=mem_image.mp H
    have mem:d∈(vertex M a).val:=by rw [e];exact own _ _
    exact ⟨a,ha,(mem_filter.mp mem).2⟩
  · rintro ⟨a,ha,s⟩
    exact mem_image.mpr ⟨a,ha,Subtype.ext (NanoconeEar.sameOrb M.turn s)⟩

theorem physical_counts {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g) :
    let M:=v.1.out.val
    let h:=(core M).card
    M.size=24*n+6*h ∧ (orbits M.turn).card=9*n+2*h+1 ∧
      (interiorVertices M).card+2=3*n+2*h := by
  classical
  let M:=v.1.out.val
  let S:=inside M
  let R:=rimFaces M
  let H:=(core M).card
  have hp:IsPatch (boundary n) M:=v.1.out.property
  have rr:R.card=3*n:=(NanoconeFixedShell.marked hn rot v).2.1
  have rs:R⊆S:=fun _ hf=>(mem_filter.mp hf).1
  have cs:H=S.card-R.card:=card_sdiff_of_subset rs
  have le:=card_le_card rs
  have o:=(outside_length (n:=n) hp)
  have ofa:outside M∈orbits (face M):=mem_image.mpr ⟨M.root,mem_univ _,rfl⟩
  have inc:S.card+1=(orbits (face M)).card:=card_erase_add_one ofa
  have parts:darts S = univ \ outside M := by
    ext x
    rw [in_darts (Subset.refl S),mem_sdiff]
    simp only [mem_univ,true_and]
    have xf:orbit (face M) x∈orbits (face M):=mem_image.mpr ⟨x,mem_univ _,rfl⟩
    change orbit (face M) x∈(orbits (face M)).erase (outside M) ↔ _
    simp only [mem_erase,xf,and_true]
    constructor
    · intro ne q;exact ne (NanoconeEar.sameOrb _ (mem_filter.mp q).2.symm)
    · intro q e;apply q;exact e ▸ own _ _
  have dcard: (darts S).card=M.size-(outside M).card:=by
    rw [parts,card_sdiff_of_subset (subset_univ _)];simp
  have ol: (outside M).card≤M.size:=by simpa using card_le_card (subset_univ (outside M))
  have sum:=area (Subset.refl S) hp
  have p:pent S=3:=hp.2.2.2.2.2.2.2.2.2.2.1
  have fs:=hp.2.2.2.2.2.2.1
  have inj:Set.InjOn (vertex M) (outside M) :=by
    intro x hx y hy eqn
    apply hp.2.2.2.2.2.2.2.1 x y ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    have mem:y∈(vertex M x).val:=by rw [eqn];exact own _ _
    exact (mem_filter.mp mem).2
  have oV:(exteriorVertices M).card=(outside M).card:=card_image_of_injOn inj
  have ic:(interiorVertices M).card=(orbits M.turn).card-(exteriorVertices M).card :=by
    rw [interiorVertices,card_sdiff_of_subset (subset_univ _)];simp [Vertex]
  have ovle:(exteriorVertices M).card≤(orbits M.turn).card:=by
    simpa [Vertex] using card_le_card (subset_univ (exteriorVertices M))
  change M.size=24*n+6*H ∧ (orbits M.turn).card=9*n+2*H+1 ∧
    (interiorVertices M).card+2=3*n+2*H
  omega

end
end NanoconeDevelopment
#print axioms NanoconeDevelopment.physical_counts
