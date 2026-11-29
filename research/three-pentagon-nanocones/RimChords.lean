import RimEdges
/-! STATUS: PARTIAL. A repeated first-shell face forces an interior chord
between outer vertices. This isolates the global geometric condition needed
for the three-side ring of physical faces. -/
namespace NanoconeRimChords
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts Equiv
private theorem orbit_cycle {k} (p : Perm (Fin k)) (d : Fin k) : p.IsCycleOn (orbit p d) := by
  have mem u : u ∈ orbit p d ↔ p.SameCycle d u := by simp [orbit]
  refine ⟨⟨fun _ hu => (mem _).2 ((mem _).1 hu).apply_right,p.injective.injOn,?_⟩,
    fun _ ha _ hb => ((mem _).1 ha).symm.trans ((mem _).1 hb)⟩
  intro y hy
  exact ⟨p.symm y,(mem _).2 ((mem _).1 hy).symm_apply_right,p.apply_symm_apply y⟩

private theorem face_closed {M : MapData} {F} (hF : F ∈ orbits (face M)) {x y} (hx : x∈F)
    (xy : (face M).SameCycle x y) : y∈F := by
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hF
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.trans xy⟩

private theorem two_turns {M : MapData} {d} (deg : degree M d=2) : M.turn (M.turn d)=d := by
  have cyc := orbit_cycle M.turn d
  have mem : d∈orbit M.turn d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
  have H := cyc.pow_card_apply mem
  change (M.turn^degree M d) d=d at H
  rw [deg] at H
  exact H

private theorem two_link {M : MapData} {w} (hp : IsPatch w M) (d) (deg : degree M (face M d)=2) :
    (face M).SameCycle (M.flip d) (M.flip (face M d)) := by
  have H := two_turns deg
  change M.turn (M.turn (M.turn (M.flip d))) = M.turn (M.flip d) at H
  have equal := M.turn.injective H
  have step : face M (M.flip (face M d))=M.flip d := by
    simp [face,Perm.mul_apply,(hp.1 _).1,equal]
  rw [←step]
  exact Perm.SameCycle.rfl.apply_left

private theorem radial {M : MapData} {w} (hp : IsPatch w M) {d} (hd : d∈outside M)
    (deg : degree M d=3) : M.flip (M.turn d) ∉ outside M := by
  intro bad
  have H := (Finset.mem_filter.mp bad).2.apply_right
  have step : face M (M.flip (M.turn d))=M.turn (M.turn d) := by simp [face,Perm.mul_apply,(hp.1 _).1]
  rw [step] at H
  have f := hp.2.2.2.2.2.2.2.1 d (M.turn (M.turn d)) ((Finset.mem_filter.mp hd).2.symm.trans H)
    Perm.SameCycle.rfl.apply_right.apply_right
  have cyc := orbit_cycle M.turn d
  have mem : d∈orbit M.turn d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
  have dd := (cyc.pow_apply_eq mem (n:=2)).1 (show (M.turn^2) d=d from f.symm)
  change degree M d ∣ 2 at dd
  rw [deg] at dd
  norm_num at dd

private theorem mark_mem {M : MapData} {n} (hp : IsPatch (boundary n) M)
    {F} (hF : F ∈ orbits (face M)) {d} (hd : starts M F d) (i) : marks M d i ∈ F := by
  fin_cases i
  · exact hd.2.2
  · exact face_closed hF hd.2.2 (two_link hp d (next_is_two hp hd.1 hd.2.1))
  · apply face_closed hF hd.2.2
    change (face M).SameCycle (M.flip d) (M.turn d)
    have step : face M (M.flip d) = M.turn d := by simp [face,Perm.mul_apply,(hp.1 _).1]
    exact step ▸ Perm.SameCycle.rfl.apply_right

private noncomputable def readMark (M : MapData) (x : Fin M.size) : Fin M.size × Fin 3 := by
  classical
  exact if M.flip x∈outside M then
    if degree M (M.flip x)=3 then (M.flip x,0) else ((face M).symm (M.flip x),1)
  else (M.turn.symm x,2)

private theorem recovers {M : MapData} {n} (hp : IsPatch (boundary n) M)
    {F d} (hd : starts M F d) (i) : readMark M (marks M d i) = (d,i) := by
  have inn : face M d∈outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd.1).2.apply_right⟩
  fin_cases i
  · simp [marks,readMark,(hp.1 _).1,hd.1,hd.2.1]
  · simp [marks,readMark,(hp.1 _).1,inn,next_is_two hp hd.1 hd.2.1]
  · simp [marks,readMark,radial hp hd.1 hd.2.1]

def outerVertex (M : MapData) (x : Fin M.size) : Prop :=
  ∃ u∈outside M, M.turn.SameCycle u x

/-- The unoriented edge of x joins two boundary vertices and neither of its
darts belongs to the outside face. -/
def chord (M : MapData) (x : Fin M.size) : Prop :=
  outerVertex M x ∧ outerVertex M (M.flip x) ∧ x∉outside M ∧ M.flip x∉outside M

private theorem outer_mark {M : MapData} {F d} (H : starts M F d) (i) : outerVertex M (marks M d i) := by
  have next (u) (hu : u∈outside M) : face M u∈outside M :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2.apply_right⟩
  have head (u) (hu : u∈outside M) : outerVertex M (M.flip u) :=
    ⟨face M u,next u hu,Perm.SameCycle.rfl.apply_left⟩
  fin_cases i
  · exact head _ H.1
  · exact head _ (next _ H.1)
  · exact ⟨d,H.1,Perm.SameCycle.rfl.apply_right⟩

theorem repeated_forces_chord {M : MapData} {n F} (hp : IsPatch (boundary n) M)
    (hf : F∈inside M) {d e} (D : starts M F d) (E : starts M F e) (different : d≠e) :
    F.card=6 ∧ chord M (M.turn d) ∧ chord M (M.turn e) := by
  classical
  have hF := (Finset.mem_erase.mp hf).2
  let S : Finset (Fin M.size) := {d,e}
  let I := S ×ˢ (Finset.univ : Finset (Fin 3))
  let f (p : Fin M.size × Fin 3) := marks M p.1 p.2
  have start (u) (hu : u∈S) : starts M F u := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl <;> assumption
  have encode (p) (hp' : p∈I) : readMark M (f p)=p :=
    recovers hp (start _ (Finset.mem_product.mp hp').1) p.2
  have inj : Set.InjOn f I := fun p h1 q h2 eqn =>
    (encode p h1).symm.trans ((congrArg (readMark M) eqn).trans (encode q h2))
  have sub : I.image f ⊆ F := by
    rintro x hx; obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hx
    exact mark_mem hp hF (start _ (Finset.mem_product.mp hp').1) p.2
  have cnt : (I.image f).card=6 := by rw [Finset.card_image_of_injOn inj]; simp [I,S,different]
  have size := hp.2.2.2.2.2.2.2.2.2.1 F hf
  have le := Finset.card_le_card sub
  have six : F.card=6 := by omega
  have eqn := Finset.eq_of_subset_of_card_le sub (by omega)
  have each {x} (hx : x∈F) : outerVertex M x := by
    rw [←eqn] at hx
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hx
    exact outer_mark (start _ (Finset.mem_product.mp hp').1) p.2
  have rad {u} (H : starts M F u) : chord M (M.turn u) := by
    have P : M.turn u∈F := mark_mem hp hF H 2
    obtain ⟨q,hq,hvert⟩ := each (face_closed hF P Perm.SameCycle.rfl.apply_right)
    have v : outerVertex M (M.flip (M.turn u)) := ⟨q,hq,hvert.of_apply_right⟩
    have out : M.turn u∉outside M := by
      intro a
      have eqn' := hp.2.2.2.2.2.2.2.1 u (M.turn u) ((Finset.mem_filter.mp H.1).2.symm.trans (Finset.mem_filter.mp a).2)
        Perm.SameCycle.rfl.apply_right
      have cyc := orbit_cycle M.turn u
      have mem : u∈orbit M.turn u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
      have dd := (cyc.pow_apply_eq mem (n:=1)).1 (by simpa using eqn'.symm)
      change degree M u ∣ 1 at dd
      rw [H.2.1] at dd; norm_num at dd
    exact ⟨each P,v,out,radial hp H.1 H.2.1⟩
  exact ⟨six,rad D,rad E⟩

open Classical in
noncomputable def rimFaces (M : MapData) := (inside M).filter (rim M)

def faceAcross (M : MapData) (d) := orbit (face M) (M.flip d)

private theorem contains {k} {g : Perm (Fin k)} {F} (H : F∈orbits g) {u} (U : u∈F) :
    orbit g u = F := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp H
  have uv := (Finset.mem_filter.mp U).2
  ext j
  simp only [orbit,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun x => uv.trans x,fun x => uv.symm.trans x⟩

theorem rim_face_has_start {M : MapData} {n} (hn : 0<n) (hp : IsPatch (boundary n) M)
    {F} (hF : F∈inside M) (hits : rim M F) : ∃ d, starts M F d := by
  classical
  by_contra! none
  let p := face M
  have back {d} (hd : d∈outside M) (hin : M.flip d∈F) : M.flip (p.symm d)∈F := by
    have two : degree M d=2 := ((hp.2.2.2.2.2.2.2.2.1 d).resolve_left (fun deg => none d ⟨hd,deg,hin⟩)).1
    have G := two_link hp (p.symm d) (by simpa [p] using two)
    simp only [show face M (p.symm d)=d from p.apply_symm_apply d] at G
    exact face_closed (Finset.mem_erase.mp hF).2 hin G.symm
  obtain ⟨d,hd,hin⟩ := hits
  have pred (j : ℕ) : (p⁻¹^j) d∈outside M ∧ M.flip ((p⁻¹^j) d)∈F := by
    induction j with
    | zero => simpa using And.intro hd hin
    | succ j ih =>
      rw [pow_succ',Perm.mul_apply]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ih.1).2.symm_apply_right⟩,
        back ih.1 ih.2⟩
  have sub : (outside M).image M.flip ⊆ F := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    have cyc : p⁻¹.SameCycle d u := ((Finset.mem_filter.mp hd).2.symm.trans (Finset.mem_filter.mp hu).2).inv
    obtain ⟨j,eqn⟩ := cyc.exists_nat_pow_eq
    exact eqn ▸ (pred j).2
  have small := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ M.flip.injective,outside_length hp] at small
  have size := hp.2.2.2.2.2.2.2.2.2.1 F hF
  omega

theorem actual_rim_image {M : MapData} {n} (hn : 0<n) (hp : IsPatch (boundary n) M) :
    (cubic M).image (faceAcross M)=rimFaces M := by
  classical
  ext F
  constructor
  · intro HF
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp HF
    have mem : M.flip d∈faceAcross M d :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
    have dOut := (Finset.mem_filter.mp hd).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_,Finset.mem_image.mpr ⟨M.flip d,Finset.mem_univ _,rfl⟩⟩,d,dOut,mem⟩
    exact fun bad => flip_not_outside hp dOut (bad ▸ mem)
  · intro HF
    obtain ⟨H,S⟩ := Finset.mem_filter.mp HF
    obtain ⟨d,st⟩ := rim_face_has_start hn hp H S
    exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨st.1,st.2.1⟩,
      contains (Finset.mem_erase.mp H).2 st.2.2⟩

/-- Excluding a chord on the radial edge at each cubic boundary vertex
suffices to make the first shell a ring of exactly 3n distinct faces. -/
theorem first_shell {M : MapData} {n} (hn : 0<n) (hp : IsPatch (boundary n) M)
    (free : ∀ d∈cubic M, ¬chord M (M.turn d)) :
    (rimFaces M).card=3*n := by
  classical
  rw [←actual_rim_image hn hp,Finset.card_image_of_injOn, cubic_count hp]
  intro d hd e he eqn
  by_contra bad
  have faceIn : faceAcross M d∈rimFaces M := by
    rw [←actual_rim_image hn hp]
    exact Finset.mem_image_of_mem _ hd
  have D (u) (hu : u∈cubic M) : starts M (faceAcross M u) u :=
    ⟨(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩⟩
  exact free d hd ((repeated_forces_chord hp (Finset.mem_filter.mp faceIn).1 (D d hd)
    (eqn.symm ▸ D e he) bad).2.1)
end NanoconeRimChords
#print axioms NanoconeRimChords.repeated_forces_chord
#print axioms NanoconeRimChords.actual_rim_image
#print axioms NanoconeRimChords.first_shell
