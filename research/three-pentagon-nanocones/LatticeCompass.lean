import DualFlux
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCore NanoconeParity NanoconeRimChords NanoconeRotation NanoconeDevelopment Equiv Finset
open private coreSub from CoreRank
open private three_names from Curvature
open private face_turn from PlanarCut
noncomputable section
def latticeVec (b:ZMod 2) (i:ZMod 3):ℤ×ℤ:=
  let v:ℤ×ℤ:=if i=0 then (1,0) else if i=1 then (-1,1) else (0,-1)
  if b=0 then v else -v

private theorem tables : ∀b:ZMod 2, ∀i:ZMod 3,
    latticeVec (b+1) i= -latticeVec b i ∧
    latticeVec b i + latticeVec b (i+1) + latticeVec b (i+1+1)=0 ∧
    wedge (latticeVec b i) (latticeVec b (i+1))=1:=by decide

private theorem integer_coordinates {M w} (hp:IsPatch w M) (a:Fin M.size→ℤ)
    (anti:∀d,kept M d → a (M.flip d)= -a d)
    (closed:∀V∈interiorVertices M,∑d∈V.val,a d=0):
    ∃p:Face M→ℤ,∀d,kept M d → a d=p (incidentFace M d)-p (incidentFace M (M.flip d)):=by
  obtain ⟨q,hq⟩:=dual_develop hp (fun d=>(a d:ℚ)) (by intro d hd;exact_mod_cast anti d hd) (by intro V hV;exact_mod_cast closed V hV)
  refine ⟨fun F=>⌊q F⌋,?_⟩
  intro d hd
  have eqn:q (incidentFace M d)=q (incidentFace M (M.flip d))+(a d:ℚ):=by linarith [hq d hd]
  dsimp only;rw [eqn,Int.floor_add_intCast];ring

/-- Integer triangular-lattice coordinates exist unconditionally on the entire
triangulated disk of any patch whose deep faces are all hexagons. -/
theorem coordinate_frame {M w} (hp:IsPatch w M) (hex:∀F∈core M,F.card=6):
    ∃ p:Face M→ℤ×ℤ, ∃ b:Fin M.size→ZMod 2, ∃ i:Fin M.size→ZMod 3,
      (∀d,¬outerVertex M d → b (M.turn d)=b d ∧ i (M.turn d)=i d+1) ∧
      (∀d∈innerMark M,b (M.flip d)=b d+1 ∧ i (M.flip d)=i d) ∧
      (∀d,¬outerVertex M d → p (incidentFace M d)-p (incidentFace M (M.flip d))=latticeVec (b d) (i d)) ∧
      ∀V∈interiorVertices M,(∑d∈V.val,dartCross p d)=1:=by
  classical
  obtain ⟨b,i,turn,rev⟩:=frame_mod hp hex
  let v (d:Fin M.size):=latticeVec (b d) (i d)
  let a (d:Fin M.size):=if outerVertex M d then -v (M.flip d) else v d
  have anti (d) (h:kept M d):a (M.flip d)= -a d:=by
    by_cases ho:outerVertex M d
    · have ofl:¬outerVertex M (M.flip d):=h.resolve_left (not_not_intro ho)
      simp [a,ho,ofl]
    by_cases hfl:outerVertex M (M.flip d)
    · simp [a,ho,hfl,(hp.1 _).1]
    · have hd:d∈innerMark M:=mem_filter.mpr ⟨mem_univ _,ho,hfl⟩
      obtain ⟨hb,hi⟩:=rev d hd
      simp only [a,if_neg hfl,if_neg ho,v,hb,hi];exact (tables _ _).1
  have triple (V:Vertex M) (hV:V∈interiorVertices M):∃ d:Fin M.size,
      d≠M.turn d ∧ d≠M.turn (M.turn d) ∧ M.turn d≠M.turn (M.turn d) ∧ M.turn (M.turn (M.turn d))=d ∧
      V.val={d,M.turn d,M.turn (M.turn d)} ∧
      (∀x∈V.val,¬outerVertex M x) :=by
    obtain ⟨d,_,eqn⟩:=mem_image.mp V.property
    have off:∀x∈V.val,¬outerVertex M x:=by
      intro x hx
      have vx:vertex M x=V:=by
        apply Subtype.ext
        rw [←eqn] at hx ⊢
        exact NanoconeEar.sameOrb _ (mem_filter.mp hx).2.symm
      exact fun h=>(mem_sdiff.mp hV).2 (vx ▸ (vertex_outer x).mpr h)
    have md:d∈V.val:=eqn ▸ NanoconeInnerShell.own _ _
    have deg:degree M d=3:=(hp.2.2.2.2.2.2.2.2.1 d).resolve_right (fun ⟨_,u,hu,s⟩=>off d md ⟨u,hu,s.symm⟩)
    obtain ⟨ab,ac,bc,cl,setV⟩:=three_names M.turn d eqn.symm (eqn ▸ deg)
    exact ⟨d,ab,ac,bc,cl,setV,off⟩
  have vec (d) (h0:¬outerVertex M d) (h1:¬outerVertex M (M.turn d)) (h2:¬outerVertex M (M.turn (M.turn d))):
      a d+a (M.turn d)+a (M.turn (M.turn d))=0 ∧ wedge (a d) (a (M.turn d))=1 :=by
    obtain ⟨b0,i0⟩:=turn d h0
    obtain ⟨b1,i1⟩:=turn (M.turn d) h1
    simp only [a,if_neg h0,if_neg h1,if_neg h2,v,b0,i0,b1,i1]
    exact (tables _ _).2
  have closed (V) (hV:V∈interiorVertices M):∑d∈V.val,a d=0:=by
    obtain ⟨d,h0,h1,h2,_,eqn,off⟩:=triple V hV
    rw [eqn] at off ⊢
    have hv:=vec d (off _ (by simp)) (off _ (by simp)) (off _ (by simp))
    simpa [h0,h1,h2,add_assoc] using hv.1
  obtain ⟨x,hx⟩:=integer_coordinates hp (fun d=>(a d).1) (fun d hd=>congrArg Prod.fst (anti d hd)) (fun V hV=>by simpa [Prod.fst_sum] using congrArg Prod.fst (closed V hV))
  obtain ⟨y,hy⟩:=integer_coordinates hp (fun d=>(a d).2) (fun d hd=>congrArg Prod.snd (anti d hd)) (fun V hV=>by simpa [Prod.snd_sum] using congrArg Prod.snd (closed V hV))
  let p (F:Face M):=(x F,y F)
  refine ⟨p,b,i,turn,rev,?_,fun V hV=>?_⟩
  · intro d nd
    have eqn:a d=p (incidentFace M d)-p (incidentFace M (M.flip d)):=Prod.ext (hx d (Or.inl nd)) (hy d (Or.inl nd))
    simpa [a,nd,v] using eqn.symm
  obtain ⟨d,h0,h1,h2,cube,eqn,off⟩:=triple V hV
  rw [eqn] at off ⊢
  have od:=off d (by simp)
  have ot:=off (M.turn d) (by simp)
  have hval:= (vec d od ot (off _ (by simp))).2
  have step (u) (h:¬outerVertex M u):a u=p (incidentFace M u)-p (incidentFace M (M.turn u)):=by
    rw [face_turn hp]
    exact Prod.ext (hx u (Or.inl h)) (hy u (Or.inl h))
  rw [step d od,step _ ot] at hval
  simp only [sum_insert (by simp [h0,h1] : d∉({M.turn d,M.turn (M.turn d)}:Finset _)),sum_insert (by simp [h2] : M.turn d∉({M.turn (M.turn d)}:Finset _)),sum_singleton,dartCross]
  simp only [← face_turn hp,cube]
  dsimp only [wedge,Prod.fst_sub,Prod.snd_sub] at hval ⊢
  linear_combination hval
theorem fixed_coordinates {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g):
    ∃p:Face v.1.out.val→ℤ×ℤ,∀ V∈interiorVertices v.1.out.val,(∑d∈V.val,dartCross p d)=1:=by
  classical
  have hp:=v.1.out.property
  obtain ⟨h,cf,ct,ord,ne⟩:=NanoconeMarkedRotation.fixed_class_lift hn rot v
  have hex:∀F∈core v.1.out.val,F.card=6:=by
    intro F f
    have insideF:=(coreSub _) f
    apply (hp.2.2.2.2.2.2.2.2.2.1 F insideF).resolve_left
    intro sz
    exact (mem_sdiff.mp f).2 (mem_filter.mpr ⟨insideF,every_pentagon_on_rim hp cf ct (preserves_outside hn hp cf ct) ord ne _ (mem_filter.mpr ⟨insideF,sz⟩)⟩)
  obtain ⟨p,_,_,_,_,_,tri⟩:=coordinate_frame hp hex
  exact ⟨p,tri⟩

end
end NanoconeFlow
#print axioms NanoconeFlow.coordinate_frame
#print axioms NanoconeFlow.fixed_coordinates
