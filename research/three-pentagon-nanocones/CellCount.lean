import CellColor
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCore NanoconeParity NanoconeRimChords NanoconeRotation NanoconeDevelopment Equiv Finset
open private three_names from Curvature
open private face_turn from PlanarCut
noncomputable section
private theorem triple {M w} (hp:IsPatch w M) (V:Vertex M) (hV:V∈interiorVertices M):∃ d:Fin M.size,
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

/-- The sum of the three (translated and possibly inverted) coordinates,
equal to three times the physical triangle's barycenter. -/
def tripleCenter {M:MapData} (P:Face M→Point) (o:Point) (down:Bool) (V:Vertex M):Point:=
  ∑ d∈V.val, sample o down (P (incidentFace M d))

theorem local_indicator {M w} (hp:IsPatch w M) (P:Face M→Point) (b:Fin M.size→ZMod 2)
    (i:Fin M.size→ZMod 3)
    (turn:∀d,¬outerVertex M d → b (M.turn d)=b d ∧ i (M.turn d)=i d+1)
    (delta:∀d,¬outerVertex M d → P (incidentFace M d)-P (incidentFace M (M.flip d))=latticeVec (b d) (i d))
    (o:Point) (down:Bool) (V:Vertex M) (hV:V∈interiorVertices M):
    (∑d∈V.val,dartCross (fun F=>color (sample o down (P F))) d)=if tripleCenter P o down V=(1,1) then 1 else 0:=by
  obtain ⟨d,h0,h1,h2,cube,eqn,off⟩:=triple hp V hV
  rw [eqn] at off
  let v (t:Fin M.size):=sample o down (P (incidentFace M t))
  have step (t) (ot:¬outerVertex M t): v (M.turn t)=v t + (if down then latticeVec (b t) (i t) else -latticeVec (b t) (i t)):=by
    have ht:=delta t ot
    rw [←face_turn hp] at ht
    dsimp only [v,sample]
    cases down <;> simp only [Bool.false_eq_true,if_false,if_true] <;> rw [←ht] <;> abel
  have od:=off d (by simp)
  have ot:=off (M.turn d) (by simp)
  obtain ⟨bt,it⟩:=turn d od
  obtain ⟨k,hk,hk'⟩:=is_dir (b d) (i d) down
  have s0:=step d od
  have s1:=step (M.turn d) ot
  rw [hk] at s0
  rw [bt,it,hk',s0] at s1
  simp only [tripleCenter,eqn,sum_insert (by simp [h0,h1]:d∉({M.turn d,M.turn (M.turn d)}:Finset _)),sum_insert (by simp [h2]:M.turn d∉({M.turn (M.turn d)}:Finset _)),sum_singleton,dartCross,←face_turn hp,cube]
  rw [←add_assoc]
  change tri (color (v d)) (color (v (M.turn d))) (color (v (M.turn (M.turn d)))) = if v d+(v (M.turn d)+v (M.turn (M.turn d)))=(1,1) then 1 else 0
  rw [s1,s0,←add_assoc]
  exact special_triangle _ _

theorem cell_count {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g)
    (P:Face v.1.out.val→Point) (b:Fin v.1.out.val.size→ZMod 2) (i:Fin v.1.out.val.size→ZMod 3)
    (turn:∀d,¬outerVertex v.1.out.val d → b (v.1.out.val.turn d)=b d ∧ i (v.1.out.val.turn d)=i d+1)
    (delta:∀d,¬outerVertex v.1.out.val d → P (incidentFace v.1.out.val d)-P (incidentFace v.1.out.val (v.1.out.val.flip d))=latticeVec (b d) (i d))
    (o:Point) (down:Bool) :
    (((interiorVertices v.1.out.val).filter fun V=>tripleCenter P o down V=(1,1)).card:ℤ) =
      ∑d∈ends v.1.out.val,dartCross (fun F=>color (sample o down (P F))) d :=by
  have h:=stokes hn rot v (fun F=>color (sample o down (P F)))
  dsimp only at h
  rw [←h,Finset.card_filter]
  push_cast
  exact sum_congr rfl (fun V hV=>(local_indicator v.1.out.property P b i turn delta o down V hV).symm)

end
end NanoconeFlow
#print axioms NanoconeFlow.cell_count
