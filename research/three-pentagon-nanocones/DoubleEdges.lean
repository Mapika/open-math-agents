import Pinches
namespace NanoconeSectors
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts NanoconeRimChords NanoconeInnerShell Equiv
open private image_face triple_image three_apply from Rotation
noncomputable section
def doubledEdges (M : MapData) : Finset (Finset (Fin M.size)) :=
  ((innerDarts M).filter (fun x=>M.flip x∈innerDarts M)).image fun x=>{x,M.flip x}

private theorem deep_image {M : MapData} {h:Perm (Fin M.size)} (cf : Commute h M.flip)
    (ct : Commute h M.turn) (co : (outside M).image h=outside M) {x} (hx:x∈innerDarts M) :
    h x∈innerDarts M := by
  classical
  have flip (d) : h (M.flip d)=M.flip (h d) := DFunLike.congr_fun cf.eq d
  have outside (d) (H:outerVertex M (h d)) : outerVertex M d := by
    obtain ⟨z,zo,H⟩ := H
    obtain ⟨b,ob,rfl⟩ := Finset.mem_image.mp (co.symm ▸ zo)
    obtain ⟨i,e⟩:=H
    exact ⟨b,ob,⟨i,h.injective ((DFunLike.congr_fun (ct.zpow_right i).eq b).trans e)⟩⟩
  obtain ⟨S,src,dst⟩ := Finset.mem_filter.mp hx
  obtain ⟨F,rf,inF⟩ := Finset.mem_biUnion.mp S
  obtain ⟨inside,d,od,edge⟩:=Finset.mem_filter.mp rf
  have fin := Finset.mem_erase.mp inside
  have ir : F.image h∈rimFaces M := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun eqn=>fin.1
      ((Finset.image_injective h.injective) (eqn.trans co.symm)),image_face fin.2 (ct.mul_right cf)⟩,
      h d,co ▸ Finset.mem_image_of_mem h od,flip d ▸ Finset.mem_image_of_mem h edge⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,ir,Finset.mem_image_of_mem h inF⟩,
    fun z=>src (outside _ z),?_⟩
  intro z
  exact dst (outside _ (flip x ▸ z))

private theorem moves_edge {M w} (hp:IsPatch w M) {h:Perm (Fin M.size)}
    (cf : Commute h M.flip) (ct : Commute h M.turn) (ord : h^3=1) (ne:h≠1)
    (F : Finset (Fin M.size)) (size:F.card=2) : F.image h≠F := by
  classical
  intro bad
  have fixed (x) : h x∈F ↔ x∈F := by conv_lhs => rw [←bad]; simp
  let u:=h.subtypePerm fixed
  have uc : u^3^1=1 := by apply Equiv.ext;intro x;apply Subtype.ext;exact three_apply ord x.val
  have no : ¬3∣Fintype.card F := by simp [size]
  obtain ⟨x,hx⟩:=Perm.exists_fixed_point_of_prime no uc
  exact ne (dart_faithful hp cf ct (congrArg Subtype.val hx))

/-- A zero-length side forces at least three different physical interior edges
to contribute both darts to the rim. -/
theorem three_double_edges {g : Perm (Fin 3)} {n} (hn : 2≤n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g)
    {F} (rF:F∈rimFaces v.1.out.val) (empty : (F ∩ innerDarts v.1.out.val).card=0) :
    3 ≤ (doubledEdges v.1.out.val).card := by
  classical
  let M:=v.1.out.val
  have hp : IsPatch (boundary n) M := v.1.out.property
  have pos:0<n:=by omega
  obtain ⟨d,st,_⟩:=(NanoconeFixedShell.marked pos rot v).2.2.2.2 F rF
  have eqn : faceAcross M d=F := NanoconeEar.face_of_mem (Finset.mem_erase.mp (Finset.mem_filter.mp rF).1).2 st.2.2
  let x:=entry M ((face M^3) d)
  obtain ⟨first,second,_⟩:=doubled_at_empty hn rot v d (Finset.mem_filter.mpr ⟨st.1,st.2.1⟩) (eqn.symm ▸ empty)
  let E:Finset (Fin M.size):={x,M.flip x}
  have mem:E∈doubledEdges M := Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨first,second⟩,rfl⟩
  obtain ⟨h,cf,ct,ord,ne⟩:=NanoconeMarkedRotation.fixed_class_lift pos rot v
  have co:=preserves_outside pos hp cf ct
  have rotate (e : Finset (Fin M.size)) (he:e∈doubledEdges M) : e.image h∈doubledEdges M := by
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp he
    obtain ⟨hz,ht⟩:=Finset.mem_filter.mp hz
    have flip : h (M.flip z)=M.flip (h z):=DFunLike.congr_fun cf.eq z
    exact Finset.mem_image.mpr ⟨h z,Finset.mem_filter.mpr ⟨deep_image cf ct co hz,
      flip ▸ deep_image cf ct co ht⟩,by simp [flip]⟩
  have sz : E.card=2 := by simp [E,Finset.card_insert_of_notMem,(hp.1 x).2.symm]
  have one := moves_edge hp cf ct ord ne E sz
  have two := moves_edge hp cf ct ord ne (E.image h) (by rw [Finset.card_image_of_injective _ h.injective,sz])
  have three : (E.image h).image h≠E := by
    intro bad;exact one ((congrArg (Finset.image h) bad).symm.trans (triple_image ord E))
  have sub : {E,E.image h,(E.image h).image h}⊆doubledEdges M := by
    intro z hz;simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact mem
    · exact rotate _ mem
    · exact rotate _ (rotate _ mem)
  have H:=Finset.card_le_card sub
  simpa [Finset.card_insert_of_notMem,one.symm,two.symm,three.symm] using H
end
end NanoconeSectors
#print axioms NanoconeSectors.three_double_edges
