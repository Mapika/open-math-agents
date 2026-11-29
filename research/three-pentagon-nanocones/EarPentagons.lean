import EarColor
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeRotation NanoconeRimStarts Equiv
namespace NanoconeEar
open Classical in
noncomputable def selected {M : MapData} (f : Face M → Bit) :=
  (orbits (face M)).filter fun F => ∃ hF : F∈orbits (face M), f ⟨F,hF⟩=1

theorem face_of_mem {M : MapData} {F d} (hF : F∈orbits (face M)) (hd : d∈F) :
    (incidentFace M d).val=F := by
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hF
  exact sameOrb _ (Finset.mem_filter.mp hd).2.symm

theorem selected_dart {M : MapData} (f : Face M → Bit) (d) :
    d∈(selected f).biUnion id ↔ f (incidentFace M d)=1 := by
  constructor
  · intro hd
    obtain ⟨F,hF,mem⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨H,one⟩ := (Finset.mem_filter.mp hF).2
    rw [show incidentFace M d=⟨F,H⟩ from Subtype.ext (face_of_mem H mem)]
    exact one
  · intro one
    exact Finset.mem_biUnion.mpr ⟨(incidentFace M d).val,
      Finset.mem_filter.mpr ⟨(incidentFace M d).property,_,one⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩⟩

theorem selected_inside {M : MapData} (f : Face M → Bit) {a} (ha : a∈outside M)
    (ext : f (incidentFace M a)=0) : selected f ⊆ inside M := by
  intro F hF
  obtain ⟨H,one⟩ := (Finset.mem_filter.mp hF).2
  refine Finset.mem_erase.mpr ⟨?_,H⟩
  rintro rfl
  have e : incidentFace M a=⟨outside M,H⟩ := Subtype.ext (face_of_mem H ha)
  rw [e,one] at ext;exact one_ne_zero ext

/-- In any rotated source patch, every interval shorter than one side
contains at most one first-shell pentagon start, for any rim origin. -/
theorem pentagon_bound {M : MapData} {n k} (hn : 0<n) (hp : IsPatch (boundary n) M)
    {h : Perm (Fin M.size)} (cf : Commute h M.flip) (ct : Commute h M.turn)
    (ord : h^3=1) (ne : h≠1) {a} (ha : a∈outside M) (short : k≤2*n+1)
    (f : Face M → Bit) (ext : f (incidentFace M a)=0)
    (rim : ∀ i<(outside M).card, f (incidentFace M (M.flip ((face M^i) a)))=if i<k then 1 else 0) :
    ((selected f).filter (fun F=>F.card=5)).card≤1 := by
  have co := preserves_outside hn hp cf ct
  obtain ⟨r,hr,one⟩ := NanoconeRimOffsets.unique_on_first_side hn hp cf ct ord ne ha
  have pin {F} (hF : F∈(selected f).filter (fun F=>F.card=5)) :
      (incidentFace M (M.flip ((face M^r.val) a))).val=F := by
    obtain ⟨s,five⟩ := Finset.mem_filter.mp hF
    have p : F∈pentagons M := Finset.mem_filter.mpr ⟨selected_inside f ha ext s,five⟩
    obtain ⟨d,st,_⟩ := unique_rim_start hn hp p (every_pentagon_on_rim hp cf ct co ord ne F p)
    obtain ⟨i,hi,eqn⟩ := (cyclic _ _).exists_pow_eq ha st.1
    have sel := (selected_dart f _).1 (Finset.mem_biUnion.mpr ⟨F,s,st.2.2⟩)
    rw [←eqn,rim i hi] at sel
    have lt : i<k := by by_contra H;simp [H] at sel
    let idx : Fin (2*n+1) := ⟨i,by omega⟩
    have good : NanoconeRimOffsets.good M ((face M^idx.val) a) := eqn ▸ ⟨F,p,st⟩
    have ix : idx=r := one idx good
    have ir : i=r.val := congrArg Fin.val ix
    exact face_of_mem (Finset.mem_filter.mp s).1 (by rw [←ir,eqn];exact st.2.2)
  exact Finset.card_le_one.mpr (fun _ hF _ hG => (pin hF).symm.trans (pin hG))
end NanoconeEar
#print axioms NanoconeEar.pentagon_bound
