import ConvexSweep
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconeRotation NanoconeCore NanoconePlanarCut NanoconeRimChords NanoconeRimOffsets NanoconeSectors NanoconeParity NanoconeDevelopment Equiv Finset
open private coreSub from CoreRank
noncomputable section
private theorem rim_bound {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g)
    (P:Face v.1.out.val→Point) (b:Fin v.1.out.val.size→ZMod 2) (i:Fin v.1.out.val.size→ZMod 3)
    (turn:∀d,¬outerVertex v.1.out.val d → b (v.1.out.val.turn d)=b d ∧ i (v.1.out.val.turn d)=i d+1)
    (rev:∀d∈innerMark v.1.out.val,b (v.1.out.val.flip d)=b d+1 ∧ i (v.1.out.val.flip d)=i d)
    (delta:∀d,¬outerVertex v.1.out.val d → P (incidentFace v.1.out.val d)-P (incidentFace v.1.out.val (v.1.out.val.flip d))=latticeVec (b d) (i d)) :
    (∑d∈ends v.1.out.val,dartCross (fun F=>color (P F)) d) ≤ 1 :=by
  classical
  let M:=v.1.out.val
  have hp:=v.1.out.property
  obtain ⟨a,ha,ww⟩:=hp.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨fwd,word⟩:∃ fwd:Bool,boundaryWord M a=if fwd then boundary n else (boundary n).reverse:=by
    rcases ww with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  let s j u:=spokeEnd M (atCubic a fwd n j u)
  let x j u:=P (incidentFace M (s j u))
  let w j u:=-latticeVec (b (s j u)) (i (s j u))
  obtain ⟨r,_,steps⟩:=physical_vectors hn rot v ha fwd word P b i turn rev delta
  have link (j:ℕ):x (j+1) 0=x j n ∧ w (j+1) 0=w j n:=by
    dsimp only [x,w,s];rw [end_side hn];exact ⟨rfl,rfl⟩
  obtain ⟨k,hk,_⟩:=is_dir (b (s 0 0)) (i (s 0 0)) false
  have bound:=loop_bound n r x w k hk steps link
  rw [scheduled hn rot v ha fwd word]
  refine le_trans (le_of_eq (sum_congr rfl (fun j _=>sum_congr rfl (fun u _=>?_)))) bound
  obtain ⟨_,deg⟩:=global_phase hn rot v ha fwd word
  let d:=cubicAt a fwd j.val u
  have cu:d∈NanoconeRimStarts.cubic M:=mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.pow_right⟩,(deg j.val (phaseIndex fwd u)).1.mpr ⟨_,rfl⟩⟩
  have dd:=delta _ (end_off hn rot v (mem_image_of_mem (spokeEnd M) cu))
  have next:= (steps j.val u).1
  change x j.val (u.val+1)=x j.val u.val+w j.val u.val at next
  rw [next]
  dsimp only [x,w,s,crossing,dartCross]
  rw [at_cubic,← dd]
  congr 2
  abel

/-- A single development of the literal physical faces counts every elementary
triangle of either orientation with multiplicity at most one. -/
theorem cell_multiplicity {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g):
    let M:=v.1.out.val
    ∃P:Face M→Point, ∃b:Fin M.size→ZMod 2,∃i:Fin M.size→ZMod 3,
      (∀d,¬outerVertex M d → b (M.turn d)=b d ∧ i (M.turn d)=i d+1) ∧
      (∀d∈innerMark M,b (M.flip d)=b d+1 ∧ i (M.flip d)=i d) ∧
      (∀d,¬outerVertex M d → P (incidentFace M d)-P (incidentFace M (M.flip d))=latticeVec (b d) (i d)) ∧
      (∀V∈interiorVertices M,(∑d∈V.val,dartCross P d)=1) ∧
      ∀ o:Point,∀ down:Bool,
    ((interiorVertices v.1.out.val).filter fun V=>tripleCenter P o down V=(1,1)).card ≤ 1 :=by
  classical
  let M:=v.1.out.val
  have hp:=v.1.out.property
  obtain ⟨h,cf,ct,ord,ne⟩:=NanoconeMarkedRotation.fixed_class_lift hn rot v
  have hex:∀F∈core M,F.card=6:=by
    intro F hf
    have hI:=(coreSub M) hf
    refine (hp.2.2.2.2.2.2.2.2.2.1 F hI).resolve_left (fun sz=>?_ )
    exact (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨hI,every_pentagon_on_rim hp cf ct (preserves_outside hn hp cf ct) ord ne F (mem_filter.mpr ⟨hI,sz⟩)⟩)
  obtain ⟨P,b,i,turn,rev,delta,unit⟩:=coordinate_frame hp hex
  refine ⟨P,b,i,turn,rev,delta,unit,fun o down=>?_⟩
  have cnt:=cell_count hn rot v P b i turn delta o down
  let B (d:Fin M.size):=if down then b d+1 else b d
  have tt (d) (hd:¬outerVertex M d):B (M.turn d)=B d ∧ i (M.turn d)=i d+1:=by
    obtain ⟨t,u⟩:=turn d hd
    change b (M.turn d)=b d at t
    exact ⟨by simp only [B,t],u⟩
  have rr (d) (hd:d∈innerMark M):B (M.flip d)=B d+1 ∧ i (M.flip d)=i d:=by
    obtain ⟨t,u⟩:=rev d hd
    change b (M.flip d)=b d+1 at t
    exact ⟨by cases down <;> simp [B,t],u⟩
  have dd (d) (hd:¬outerVertex M d):
      sample o down (P (incidentFace M d))-sample o down (P (incidentFace M (M.flip d)))=latticeVec (B d) (i d):=by
    have eqn:=delta d hd
    have neg (b:ZMod 2) (i:ZMod 3):latticeVec (b+1) i= -latticeVec b i:=by revert b i;decide
    cases down <;> simp only [B,sample,Bool.false_eq_true,if_false,if_true]
    · rw [←eqn];abel
    · rw [neg,←eqn];abel
  have bound:=rim_bound hn rot v (fun F=>sample o down (P F)) B i tt rr dd
  exact_mod_cast cnt.trans_le bound
end
end NanoconeFlow
#print axioms NanoconeFlow.cell_multiplicity
