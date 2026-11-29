import Closure
namespace NanoconeSectors
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts NanoconeRimChords NanoconeInnerShell NanoconeRimEdges Equiv
open private count_run from RimEdges
open private contact_interval from Contacts
noncomputable section

private theorem middle {g : Perm (Fin 3)} (rot:g*g≠1) (v:ConeCount.Symmetric.fixed 2 g)
    (nonempty : ∀ F∈rimFaces v.1.out.val, (F∩innerDarts v.1.out.val).card≠0) :
    ∀ F∈rimFaces v.1.out.val, (F∩innerDarts v.1.out.val).card=1 := by
  classical
  let M:=v.1.out.val
  let R:=rimFaces M
  let H (j:ℕ):= R.filter fun F=>(F∩innerDarts M).card=j
  have zero : H 0=∅ := Finset.eq_empty_of_forall_notMem (fun F h=>nonempty F (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
  have hc : (H 0).card=0 := by rw [zero];rfl
  have hist:=histogram (by decide) rot v
  change ((H 0).card=3 ∧ _) ∨ ((H 0).card=0 ∧ (H 1).card=6 ∧ _) at hist
  have all1 := (hist.resolve_left (fun h=>by omega)).2.1
  have rc : R.card=6 := (NanoconeFixedShell.marked (by decide) rot v).2.1
  have eqn : H 1=R := Finset.eq_of_subset_of_card_le (Finset.filter_subset ..) (by omega)
  intro F hf
  exact (Finset.mem_filter.mp (eqn.symm ▸ hf : F∈H 1)).2

/-- If all six rim segments are nonempty, their reversals give the six
darts of one actual non-rim hexagon in the opposite orientation. -/
theorem hex_core {g : Perm (Fin 3)} (rot:g*g≠1) (v:ConeCount.Symmetric.fixed 2 g)
    (nonempty : ∀ F∈rimFaces v.1.out.val, (F∩innerDarts v.1.out.val).card≠0) :
    let M:=v.1.out.val
    let G:=(innerDarts M).image M.flip
    G∈inside M ∧ G∉rimFaces M ∧ G.card=6 := by
  classical
  let M:=v.1.out.val
  let f:=face M
  let I:=innerDarts M
  let G:=I.image M.flip
  have hp : IsPatch (boundary 2) M := v.1.out.property
  have sing:=middle rot v nonempty
  have sf (d) (hd:d∈cubic M) : faceAcross M d ∩ I = {entry M d} := by
    have rf:faceAcross M d∈rimFaces M := by rw [←actual_rim_image (by decide) hp]; exact Finset.mem_image_of_mem _ hd
    obtain ⟨seteq,length⟩:=face_side (by decide) rot v d hd
    rw [←length,sing _ rf] at seteq
    simpa [entry] using seteq
  have prev (x) (hx:x∈I) : ∃ y∈I, f (M.flip y)=M.flip x := by
    obtain ⟨F,rf,xf⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp hx).1
    obtain ⟨d,st,uq⟩:=(NanoconeFixedShell.marked (by decide) rot v).2.2.2.2 F rf
    have hf: F∈orbits f:=(Finset.mem_erase.mp (Finset.mem_filter.mp rf).1).2
    have eqn:faceAcross M d=F:=NanoconeEar.face_of_mem hf st.2.2
    have hd : d∈cubic M:=Finset.mem_filter.mpr ⟨st.1,st.2.1⟩
    have isent : x=entry M d := by
      have H : x∈faceAcross M d∩I := Finset.mem_inter.mpr ⟨eqn.symm ▸ xf,hx⟩
      rwa [sf d hd,Finset.mem_singleton] at H
    obtain ⟨k,kd,stop,between,_,_,last,off⟩:=walk (by decide) rot v d hd
    have gap:=count_run st.1 (m:=k) (by rw [outside_length hp];omega) (contact_interval hp hf st uq k (by omega) between stop)
    have len: F.card-(k+2)=1 := by
      have B:=(face_side (by decide) rot v d hd).2
      rw [eqn,sing F rf,gap] at B
      exact B.symm
    let e:=(f^k) d
    change (f^((faceAcross M d).card-(k+2))) (entry M d)=spokeEnd M e at last
    rw [eqn,len,pow_one,←isent] at last
    have eo:e∈outside M:= Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp st.1).2.pow_right⟩
    have ed:e∈cubic M:=Finset.mem_filter.mpr ⟨eo,stop⟩
    have B : entry M e∈I := Finset.mem_inter.mp ((sf e ed).symm ▸ Finset.mem_singleton_self _) |>.2
    have offe:¬outerVertex M (spokeEnd M e) := by
      rw [←last,isent]
      simpa [entry,f] using off 1 (by change 1≤(faceAcross M d).card-(k+2);rw [eqn,len])
    have H := (turns (e:=e) hp last offe).1
    refine ⟨entry M e,B,?_⟩
    change M.turn (M.flip (M.flip (entry M e)))=M.flip x
    rw [(hp.1 _).1,H,M.turn.apply_symm_apply]
  have back : G⊆G.image f := by
    intro t ht;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ht
    obtain ⟨y,hy,eqn⟩:=prev x hx
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hy,eqn⟩
  have closed:G.image f=G := (Finset.eq_of_subset_of_card_le back (Finset.card_image_le)).symm
  have Gsize : G.card=6 := (Finset.card_image_of_injective _ M.flip.injective).trans (inner_card (by decide) rot v)
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega : 0<G.card)
  let F:=orbit f x
  have sub : F⊆G := by
    intro y hy
    obtain ⟨i,rfl⟩:=(Finset.mem_filter.mp hy).2.exists_nat_pow_eq
    clear hy
    induction i with
    | zero => simpa using hx
    | succ i ih => rw [pow_succ',Perm.mul_apply];exact closed ▸ Finset.mem_image_of_mem _ ih
  have away (d) (hd:d∈G) : ¬outerVertex M d ∧ ¬outerVertex M (M.flip d) := by
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hd
    obtain ⟨_,s,t⟩:=Finset.mem_filter.mp hb
    exact ⟨t,(hp.1 _).1.symm ▸ s⟩
  have insideF : F∈inside M := Finset.mem_erase.mpr ⟨fun eqn=>(away _ hx).1 ⟨_,eqn ▸ own f x,Perm.SameCycle.rfl⟩,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  have nr:F∉rimFaces M := by
    intro ri
    obtain ⟨d,od,fd⟩:=(Finset.mem_filter.mp ri).2
    exact (away _ (sub fd)).2 ⟨_,od,by rw [(hp.1 _).1]⟩
  have six:F.card=6 := by
    apply (hp.2.2.2.2.2.2.2.2.2.1 F insideF).resolve_left
    intro five
    obtain ⟨h,cf,ct,ord,ne⟩:=NanoconeMarkedRotation.fixed_class_lift (by decide) rot v
    exact nr (Finset.mem_filter.mpr ⟨insideF,every_pentagon_on_rim hp cf ct (preserves_outside (by decide) hp cf ct) ord ne _ (Finset.mem_filter.mpr ⟨insideF,five⟩)⟩)
  have eqn:F=G:=Finset.eq_of_subset_of_card_le sub (by omega)
  change G∈inside M ∧ G∉rimFaces M ∧ G.card=6
  rw [←eqn]
  exact ⟨insideF,nr,six⟩
end
end NanoconeSectors
#print axioms NanoconeSectors.hex_core
