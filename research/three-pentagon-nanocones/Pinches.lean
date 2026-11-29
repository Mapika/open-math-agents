import Turns
/-! An empty corner sector forces a genuine doubled interior edge for n≥2. -/
namespace NanoconeSectors
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts NanoconeRimChords NanoconeRimEdges NanoconeInnerShell Equiv
open private contact_interval from Contacts
open private count_run from RimEdges
open private three_step from Sectors
theorem doubled_at_empty {g : Perm (Fin 3)} {n} (hn : 2≤n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g)
    (d : Fin v.1.out.val.size) (hd:d∈cubic v.1.out.val)
    (empty : (faceAcross v.1.out.val d ∩ innerDarts v.1.out.val).card=0) :
    let M:=v.1.out.val
    let x:=entry M ((face M^3) d)
    x∈innerDarts M ∧ M.flip x∈innerDarts M ∧ face M (M.flip x)=spokeEnd M d := by
  classical
  let M:=v.1.out.val
  let f:=face M
  let F:=faceAcross M d
  let e:=(f^3) d
  let x:=entry M e
  have hp : IsPatch (boundary n) M:=v.1.out.property
  have pos : 0<n := by omega
  obtain ⟨k,kg,stop,between,sz,_,endEq,off⟩ := walk pos rot v d hd
  have RF : F∈rimFaces M := by rw [←actual_rim_image pos hp];exact Finset.mem_image_of_mem _ hd
  have hf := (Finset.mem_filter.mp RF).1
  obtain ⟨a,_,un⟩:=(NanoconeFixedShell.marked pos rot v).2.2.2.2 F RF
  have sd : starts M F d := ⟨(Finset.mem_filter.mp hd).1,(Finset.mem_filter.mp hd).2,own _ _⟩
  have fc := count_run sd.1 (m:=k) (by rw [outside_length hp];omega)
    (contact_interval hp (Finset.mem_erase.mp hf).2 sd (fun b hb=>(un b hb).trans (un d sd).symm) k (by omega) between stop)
  have A:=(face_side pos rot v d hd).2
  rw [fc,empty] at A
  change F.card=5 ∨ F.card=6 at sz
  change 0=F.card-(k+2) at A
  have k3:k=3 := by omega
  clear fc;subst k
  change (f^(F.card-(3+2))) (entry M d)=spokeEnd M e at endEq
  rw [←A,pow_zero,Perm.one_apply] at endEq
  have eo:e∈outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp sd.1).2.pow_right⟩
  have ed : e∈cubic M := Finset.mem_filter.mpr ⟨eo,stop⟩
  obtain ⟨l,lg,ls,low,esize,_,elast,eoff⟩:=walk pos rot v e ed
  have next := long_not_next hn hp hd (between 2 (by decide) (by decide))
  have step : (f^2) e=(f^5) d := by dsimp [e];rw [←Perm.mul_apply,←pow_add]
  have edg : degree M ((f^2) e)=3 := step ▸ next
  have l2 : l=2 := by rcases lg with H|rfl;exact H;have bad:=low 2 (by decide) (by decide);change degree M ((f^2) e)=2 at bad;omega
  rcases l2 with rfl
  have D (i : ℕ) (hi:i≤1) : ¬outerVertex M ((f^i) x) := by
    apply eoff
    change i≤(faceAcross M e).card-(2+2)
    change (faceAcross M e).card=5 ∨ (faceAcross M e).card=6 at esize
    omega
  have ox : ¬outerVertex M x := by simpa using D 0 (by decide)
  have oy : ¬outerVertex M (M.flip x) := by
    rintro ⟨b,hb,H⟩
    exact D 1 (by decide) ⟨b,hb,by simpa [f,face,Perm.mul_apply] using H.apply_right⟩
  have opp (s) (hs:s∈outside M) : faceAcross M s∈rimFaces M := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩,s,hs,own _ _⟩
    exact fun E=>flip_not_outside hp hs (E ▸ own (face M) (M.flip s))
  have E (s) : f (M.flip s)=M.turn s := by simp [f,face,Perm.mul_apply,(hp.1 _).1]
  have X : x∈faceAcross M e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    have h : f.SameCycle (M.flip e) (f (f (M.flip e))) := Perm.SameCycle.rfl.apply_right.apply_right
    change f.SameCycle (M.flip e) (f (M.turn e))
    simpa only [E] using h⟩
  have main : x∈innerDarts M := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,opp e eo,X⟩,ox,oy⟩
  have rev : f (M.flip x)=spokeEnd M d := by
    let t:=f.symm (spokeEnd M d)
    have tfin : f t=spokeEnd M d := f.apply_symm_apply _
    have depth : ¬outerVertex M (spokeEnd M d) := by
      intro H
      have H' : outerVertex M (entry M d) := by
        obtain ⟨b,hb,t⟩:=H;exact ⟨b,hb,t.apply_right⟩
      exact off 0 (by omega) (by simpa [entry] using H')
    have tt : x=M.flip t := (turns hp tfin depth).2 endEq
    rw [tt,(hp.1 _).1,tfin]
  let a:=f.symm d
  have ao : a∈outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp sd.1).2.symm_apply_right⟩
  have da : degree M (f a)=3 := by simpa [a] using sd.2.1
  have z:=three_step hp a da
  change f (spokeEnd M (f a))=M.flip a at z
  have A' : f a=d := f.apply_symm_apply d
  rw [A'] at z
  have inF : M.flip x ∈ faceAcross M a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    have h : f.SameCycle (f (f (M.flip x))) (M.flip x) := Perm.SameCycle.rfl.apply_left.apply_left
    simpa only [rev,z] using h⟩
  exact ⟨main,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,opp a ao,inF⟩,oy,(hp.1 x).1.symm ▸ ox⟩,rev⟩
end NanoconeSectors
#print axioms NanoconeSectors.doubled_at_empty
