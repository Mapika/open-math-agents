import GlobalPhase
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconeRotation NanoconePlanarCut NanoconeRimPhases NanoconeRimOffsets NanoconeRimEdges NanoconeRimStarts NanoconeRimChords NanoconeSectors NanoconeInnerShell Equiv Finset
open private phaseIndex_inj from RimOffsets

def cubicAt {M:MapData} {n:ℕ} (a:Fin M.size) (fwd:Bool) (j:ℕ) (u:Fin n) :=
  (face M ^ (j*(2*n+1)+(phaseIndex fwd u).val)) a

private theorem face_card {M n} (hp:IsPatch (boundary n) M) (hn:0<n) {d:Fin M.size}
    (hd:d∈cubic M) : (faceAcross M d).card=5 ↔ good M d := by
  classical
  have hf:faceAcross M d∈rimFaces M:=by rw [←actual_rim_image hn hp];exact mem_image_of_mem _ hd
  constructor
  · intro h; exact ⟨_,mem_filter.mpr ⟨(mem_filter.mp hf).1,h⟩,(mem_filter.mp hd).1,(mem_filter.mp hd).2,own _ _⟩
  · rintro ⟨F,hF,st⟩
    have eqn:faceAcross M d=F:=NanoconeEar.face_of_mem (mem_erase.mp (mem_filter.mp hF).1).2 st.2.2
    exact eqn ▸ (mem_filter.mp hF).2

/-- The complete cyclic pattern of boundary turns is determined by a single
offset. The two exceptional positions are the pentagon and the long gap;
each contributes a turn of sixty degrees, and they can coincide. -/
theorem phase_turns {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1)
    (v:ConeCount.Symmetric.fixed n g) {a} (ha:a∈outside v.1.out.val) (fwd:Bool)
    (word:boundaryWord v.1.out.val a=if fwd then boundary n else (boundary n).reverse)
    (b : Fin v.1.out.val.size → ZMod 2) (i : Fin v.1.out.val.size → ZMod 3)
    (turn : ∀ d, ¬outerVertex v.1.out.val d → b (v.1.out.val.turn d)=b d ∧ i (v.1.out.val.turn d)=i d+1)
    (rev : ∀ d∈NanoconeParity.innerMark v.1.out.val, b (v.1.out.val.flip d)=b d+1 ∧ i (v.1.out.val.flip d)=i d) :
    let M:=v.1.out.val
    ∃ r:Fin n,good M (cubicAt a fwd 0 r) ∧ ∀ j (u:Fin n),
      let d:=cubicAt a fwd j u
      let k:=if u.val+1=n then 3 else 2
      let e:=(face M^k) d
      let l:ℕ:=2-(if u=r then 1 else 0)-(if u.val+1=n then 1 else 0)
      degree M e=3 ∧
      incidentFace M (spokeEnd M e)=incidentFace M (M.flip (spokeEnd M d)) ∧
      b (spokeEnd M e)=b (spokeEnd M d)+(l:ZMod 2) ∧
      i (spokeEnd M e)=i (spokeEnd M d)+1+(l:ZMod 3) :=by
  classical
  let M:=v.1.out.val
  let f:=face M
  let L:=2*n+1
  obtain ⟨r,phase⟩:=global_phase hn rot v ha fwd word
  refine ⟨r,(phase 0 (phaseIndex fwd r)).2.mpr rfl,fun j u=>?_⟩
  let d:=cubicAt a fwd j u
  let off:=(phaseIndex fwd u).val
  let k:=if u.val+1=n then 3 else 2
  have hu:=u.isLt
  have type0:=phase j (phaseIndex fwd u)
  have d3:degree M d=3:=type0.1.mpr ⟨u,rfl⟩
  have od:d∈outside M:=mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.pow_right⟩
  have hd:d∈cubic M:=mem_filter.mpr ⟨od,d3⟩
  have face5:(faceAcross M d).card=5 ↔ u=r:=(face_card v.1.out.property hn hd).trans (type0.2.trans (phaseIndex_inj fwd).eq_iff)
  have ext (w:ℕ): (f^w) d = (f^(j*L+(off+w))) a :=by
    dsimp only [d,cubicAt,off]
    rw [←Perm.mul_apply,←pow_add]
    congr 2;dsimp only [L];omega
  have ktrue : ∀ k':ℕ, (k'=2 ∨ k'=3) → degree M ((f^k') d)=3 →
       (∀ w, 0<w → w<k' → degree M ((f^w) d)=2) → k'=k := by
    intro k' val stop gap
    have uf:u.val<n:=u.isLt
    by_cases endp:u.val+1=n
    · have fail : degree M ((f^2) d)≠3 :=by
        rw [ext]
        cases fwd with
        | false =>
          have offeq:off+2=2*n:=by dsimp [off,phaseIndex];omega
          rw [offeq]
          let idx:Fin (2*n+1):=⟨2*n,by omega⟩
          intro cubic
          obtain ⟨q,hq⟩:=(phase j idx).1.mp cubic
          have vq:=congrArg Fin.val hq
          change 2*n=2*q.val at vq;omega
        | true =>
          have offeq:off+2=L+1:=by dsimp [off,phaseIndex,L];omega
          rw [offeq,show j*L+(L+1)=(j+1)*L+1 by rw [Nat.add_mul];omega]
          let idx:Fin (2*n+1):=⟨1,by omega⟩
          intro cubic
          obtain ⟨q,hq⟩:=(phase (j+1) idx).1.mp cubic
          have vq:=congrArg Fin.val hq
          change 1=2*q.val+2 at vq;omega
      simp only [k,if_pos endp];rcases val with rfl|rfl <;> omega
    · have yes : degree M ((f^2) d)=3 :=by
        let next:Fin n:=⟨u.val+1,by omega⟩
        have eqn : off+2=(phaseIndex fwd next).val:=by cases fwd <;> simp [off,phaseIndex,next] <;> omega
        rw [ext,eqn]
        exact (phase j (phaseIndex fwd next)).1.mpr ⟨next,rfl⟩
      simp only [k,if_neg endp]
      rcases val with rfl|rfl
      · rfl
      · have hh:=gap 2 (by decide) (by decide);omega
  obtain ⟨k',gk,stop,gaps,le2,link,hb,hi⟩:=sector_direction hn rot v b i turn rev d hd
  have kk:=ktrue k' gk stop gaps
  subst k'
  have sz:= (v.1.out.property.2.2.2.2.2.2.2.2.2.1 (faceAcross M d)
    ((mem_filter.mp (show faceAcross M d∈rimFaces M by
      rw [←actual_rim_image hn v.1.out.property];exact mem_image_of_mem _ hd)).1))
  have ell: (faceAcross M d).card-(k+2)=2-(if u=r then 1 else 0)-(if u.val+1=n then 1 else 0):=by
    change (faceAcross M d).card=5 ∨ (faceAcross M d).card=6 at sz
    by_cases p:u=r
    · subst u
      have fs:=face5.mpr rfl
      by_cases last:r.val+1=n <;> simp [k,fs,last]
    · have fs: (faceAcross M d).card=6:=sz.resolve_left (fun h=>p (face5.mp h))
      by_cases last:u.val+1=n <;> simp [k,fs,p,last]
  rw [ell] at hb hi
  exact ⟨stop,link,hb,hi⟩
end NanoconeFlow
#print axioms NanoconeFlow.phase_turns
