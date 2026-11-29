import InteriorEuler
import SpokeVertices
namespace NanoconeDevelopment
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCore NanoconeCurvature NanoconeRimStarts NanoconeRimChords NanoconeInnerShell NanoconeRotation NanoconeRimEdges NanoconeSectors Finset Equiv NanoconeParity
open private mark_flip from AlignedColor
noncomputable section

def wedge (a b:ℤ×ℤ) : ℤ := a.1*b.2-a.2*b.1

def dartCross {M:MapData} (coord:Face M→ℤ×ℤ) (d:Fin M.size) : ℤ :=
  wedge (coord (incidentFace M d)) (coord (incidentFace M (M.flip d)))

/-- Summing signed face-coordinate areas over all interior vertex triangles
leaves only the three sides' spoke terms. Coordinates need no injectivity,
and the equality holds even for assignments of arbitrary signed areas. -/
theorem stokes {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g)
    (p:Face v.1.out.val→ℤ×ℤ) :
    let M:=v.1.out.val
    (∑V∈interiorVertices M,∑d∈V.val,dartCross p d) =
      ∑d∈ends M,dartCross p d := by
  classical
  let M:=v.1.out.val
  have hp:IsPatch (boundary n) M:=v.1.out.property
  let I:=interiorVertices M
  let A:=I.biUnion (fun V=>V.val)
  let B:=innerMark M
  let T:=ends M
  have memA (x) : x∈A ↔ ¬outerVertex M x :=by
    constructor
    · intro h
      obtain ⟨V,iv,vx⟩:=mem_biUnion.mp h
      have e:vertex M x=V:=by
        obtain ⟨y,_,eqV⟩:=mem_image.mp V.property
        rw [←eqV] at vx
        exact Subtype.ext ((NanoconeEar.sameOrb M.turn (mem_filter.mp vx).2.symm).trans eqV)
      exact fun o=>(mem_sdiff.mp iv).2 (e ▸ (vertex_outer x).mpr o)
    · intro o
      exact mem_biUnion.mpr ⟨vertex M x,mem_sdiff.mpr ⟨mem_univ _,fun x'=>
        o ((vertex_outer x).mp x')⟩,own _ x⟩
  have intoT (x) (off:¬outerVertex M x) (rim:outerVertex M (M.flip x)) : x∈T :=by
    have no:x∉outside M:=fun h=>off ⟨x,h,Perm.SameCycle.rfl⟩
    have no':M.flip x∉outside M:=by
      intro h
      have oc:face M (M.flip x)∈outside M:=mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.apply_right⟩
      have hit:M.turn x∈outside M:=by simpa [face,Perm.mul_apply,(hp.1 _).1] using oc
      exact off ⟨M.turn x,hit,Perm.SameCycle.rfl.apply_left⟩
    obtain ⟨i,oi,ci,link⟩:=spoke_at_vertex hp rim no' (by simpa [(hp.1 _).1] using no)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨oi,ci⟩,(congrArg M.flip link.symm).trans (hp.1 x).1⟩
  have un:A=B∪T :=by
    ext x;rw [memA,mem_union]
    constructor
    · intro off;by_cases rim:outerVertex M (M.flip x)
      · exact Or.inr (intoT x off rim)
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _,off,rim⟩)
    · rintro (b|t)
      · exact (mem_filter.mp b).2.1
      · exact end_off hn rot v t
  have dis:Disjoint B T:=by
    apply disjoint_left.mpr
    intro x b t
    obtain ⟨i,oi,rfl⟩:=mem_image.mp t
    have rim:outerVertex M (M.flip (spokeEnd M i)):=by
      rw [spokeEnd,(hp.1 _).1]
      exact ⟨i,(mem_filter.mp oi).1,Perm.SameCycle.rfl.apply_right⟩
    exact (mem_filter.mp b).2.2 rim
  have vert_dis:(I:Set (Vertex M)).PairwiseDisjoint (fun V=>V.val):=by
    intro V _ W _ neq
    apply disjoint_left.mpr;intro x hV hW
    obtain ⟨a,_,eqV⟩:=mem_image.mp V.property
    obtain ⟨b,_,eqW⟩:=mem_image.mp W.property
    change x∈V.val at hV;change x∈W.val at hW
    rw [←eqV] at hV;rw [←eqW] at hW
    exact neq (Subtype.ext (eqV.symm.trans ((NanoconeEar.sameOrb M.turn ((mem_filter.mp hV).2.trans (mem_filter.mp hW).2.symm)).trans eqW)))
  have zero:(∑ d∈B,dartCross p d)=0:=by
    apply Finset.sum_involution (fun x _=>M.flip x)
    · intro x _
      change wedge (p (incidentFace M x)) (p (incidentFace M (M.flip x))) +
        wedge (p (incidentFace M (M.flip x))) (p (incidentFace M (M.flip (M.flip x)))) = 0
      rw [(hp.1 x).1]; unfold wedge;ring
    · intro x _ _;exact (hp.1 x).2
    · intro x bx;exact (mark_flip hp x).mp bx
    · intro x _;exact (hp.1 x).1
  change (∑V∈I,∑d∈V.val,dartCross p d)=∑d∈T,dartCross p d
  rw [←sum_biUnion vert_dis]
  change (∑d∈A,dartCross p d)=_
  rw [un,sum_union dis,zero,zero_add]

theorem unit_area {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g)
    (p:Face v.1.out.val→ℤ×ℤ)
    (unit:∀ V∈interiorVertices v.1.out.val, (∑ d∈V.val,dartCross p d)=1) :
    (∑d∈ends v.1.out.val,dartCross p d)+2 = 3*(n:ℤ)+2*((core v.1.out.val).card:ℤ) := by
  have area:=stokes hn rot v p
  dsimp only at area
  rw [sum_congr rfl unit] at area
  simp only [sum_const,nsmul_eq_mul,mul_one] at area
  rw [←area]
  exact_mod_cast (physical_counts hn rot v).2.2

end
end NanoconeDevelopment
#print axioms NanoconeDevelopment.stokes
#print axioms NanoconeDevelopment.unit_area
