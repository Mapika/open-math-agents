import FaceFlux
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCore NanoconeParity NanoconeRimChords NanoconeRotation NanoconeCurvature Equiv Finset
open private three_names from Curvature
open private orbit_surj orbit_same from PlanarCut
open private near from CorePerimeter
open private coreSub from CoreRank
noncomputable section

private theorem cyclicLabels {M w} (hp:IsPatch w M):
    ∃ t:Fin M.size→ZMod 3, ∀ d,¬outerVertex M d → t (M.turn d)=t d+1 := by
  classical
  choose rep hrep using orbit_surj M.turn
  let t (d:Fin M.size):ZMod 3 :=
    let x:=rep (vertex M d)
    if d=x then 0 else if d=M.turn x then 1 else 2
  refine ⟨t,fun d h=>?_⟩
  let x:=rep (vertex M d)
  have ve:vertex M (M.turn d)=vertex M d:=orbit_same _ Perm.SameCycle.rfl.apply_left
  have e:orbit M.turn x=orbit M.turn d:=congrArg Subtype.val (hrep (vertex M d))
  have sz:degree M d=3:=(hp.2.2.2.2.2.2.2.2.1 d).resolve_right (fun ⟨_,u,hu,same⟩=>h ⟨u,hu,same.symm⟩)
  obtain ⟨e0,e1,e2,cube,cover⟩:=three_names M.turn x e.symm sz
  have mem:=NanoconeInnerShell.own M.turn d
  rw [cover] at mem
  simp only [mem_insert,mem_singleton] at mem
  change (if M.turn d=rep (vertex M (M.turn d)) then 0 else if M.turn d=M.turn (rep (vertex M (M.turn d))) then 1 else 2:ZMod 3)=_
  rw [ve]
  change (if M.turn d=x then 0 else if M.turn d=M.turn x then 1 else 2:ZMod 3)=(if d=x then 0 else if d=M.turn x then 1 else 2)+1
  rcases mem with eqn|eqn|eqn <;> rw [eqn] <;> simp [cube,Ne.symm e0,Ne.symm e1,Ne.symm e2] <;> decide

theorem frame_mod {M w} (hp:IsPatch w M) (hex:∀F∈core M,F.card=6):
    ∃ row:Fin M.size→ZMod 2, ∃ axis:Fin M.size→ZMod 3,
      (∀ d,¬outerVertex M d → row (M.turn d)=row d ∧ axis (M.turn d)=axis d+1) ∧
      (∀ d∈innerMark M,row (M.flip d)=row d+1 ∧ axis (M.flip d)=axis d) := by
  classical
  obtain ⟨t,ht⟩:=cyclicLabels hp
  obtain ⟨p,hp₂⟩:=develop hp (fun _=> (1:ZMod 2)) (fun _ _=>by decide) (fun F hf=>by simp [hex F hf];decide)
  let dif (d):ZMod 3:=t (M.flip d)-t d
  have cycle F (hf:F∈core M):∑d∈F,dif d=0:=by
    have mark (d) (hd:d∈F):¬outerVertex M (M.flip d):=(near hp (mem_biUnion.mpr ⟨F,hf,hd⟩)).2
    have diff (d) (hd:d∈F) : dif d=t (face M d)-t d-1:=by
      have h:=ht (M.flip d) (mark d hd)
      change t (face M d)=t (M.flip d)+1 at h
      dsimp [dif];rw [h];ring
    have cyc:(face M).IsCycleOn F:=by
      obtain ⟨e,_,eqn⟩:=mem_image.mp (mem_erase.mp (coreSub M hf)).2
      rw [←eqn];exact NanoconeEar.cyclic _ _
    have perm : (∑ d∈F,t (face M d))=∑ d∈F,t d:=by
      have seteq:F.image (face M)=F:=by
        apply Finset.coe_injective
        rw [coe_image];exact cyc.1.image_eq
      rw [←seteq] at *
      simpa only [sum_image (fun _ _ _ _ h=> (face M).injective h)] using congrArg (fun X:Finset (Fin M.size)=>∑ i∈X,t i) seteq
    rw [sum_congr rfl diff,sum_sub_distrib,sum_sub_distrib,perm,sub_self,sum_const,hex F hf]
    decide
  obtain ⟨q,hq⟩:= develop hp dif (fun d _=>by dsimp [dif];rw [(hp.1 d).1];ring) cycle
  refine ⟨fun d=>p (vertex M d),fun d=>t d+q (vertex M d),?_,?_⟩
  · intro d nd
    have eqn:vertex M (M.turn d)=vertex M d:=orbit_same _ Perm.SameCycle.rfl.apply_left
    dsimp only;rw [eqn,ht d nd];simp [add_right_comm]
  · intro d hd
    have h:=hp₂ d hd
    have a:=hq d hd
    dsimp [dif] at a
    constructor
    · have ne : (1:ZMod 2)= -1:=by decide
      linear_combination h -ne
    · linear_combination a
end
end NanoconeFlow
#print axioms NanoconeFlow.frame_mod
