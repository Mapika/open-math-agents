import CellMultiplicity
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconeRotation NanoconeCore NanoconePlanarCut NanoconeRimChords NanoconeRimOffsets NanoconeSectors NanoconeParity NanoconeDevelopment Equiv Finset
open private triple from CellCount
open private face_turn from PlanarCut
noncomputable section

def center3 {M:MapData} (P:Face M→Point) (V:Vertex M):Point:=∑d∈V.val,P (incidentFace M d)

theorem detect {M w} (hp:IsPatch w M) (P:Face M→Point) (b:Fin M.size→ZMod 2)
    (i:Fin M.size→ZMod 3)
    (turn:∀d,¬outerVertex M d → b (M.turn d)=b d ∧ i (M.turn d)=i d+1)
    (delta:∀d,¬outerVertex M d → P (incidentFace M d)-P (incidentFace M (M.flip d))=latticeVec (b d) (i d))
    (V:Vertex M) (hV:V∈interiorVertices M):
    ∃ o:Point, ∃down:Bool,tripleCenter P o down V=(1,1):=by
  obtain ⟨d,h0,h1,h2,cube,eqn,off⟩:=triple hp V hV
  rw [eqn] at off
  let x (d:Fin M.size):=P (incidentFace M d)
  have step t (ot:¬outerVertex M t):x (M.turn t)=x t-latticeVec (b t) (i t):=by
    have ht:=delta t ot
    rw [←face_turn hp] at ht
    dsimp only [x];rw [←ht];abel
  have od:=off d (by simp)
  have ot:=off (M.turn d) (by simp)
  obtain ⟨bt,it⟩:=turn d od
  obtain ⟨k,hk,hk'⟩:=is_dir (b d) (i d) false
  simp only [Bool.false_eq_true,if_false] at hk hk'
  have s0:=step d od
  have s1:=step (M.turn d) ot
  rw [sub_eq_add_neg,hk] at s0
  rw [bt,it,sub_eq_add_neg,hk',s0] at s1
  simp only [tripleCenter,eqn,sum_insert (by simp [h0,h1]:d∉({M.turn d,M.turn (M.turn d)}:Finset _)),sum_insert (by simp [h2]:M.turn d∉({M.turn (M.turn d)}:Finset _)),sum_singleton]
  change ∃o down,sample o down (x d)+(sample o down (x (M.turn d))+sample o down (x (M.turn (M.turn d))))=(1,1)
  rw [s1,s0]
  generalize x d = p
  obtain ⟨a,b⟩:=p
  fin_cases k
  · exact ⟨(a,b),false,by ext <;> norm_num [sample,dirs,turn60]⟩
  · exact ⟨(a,b+1),true,by ext <;> norm_num [sample,dirs,turn60]⟩
  · exact ⟨(a-1,b),false,by ext <;> norm_num [sample,dirs,turn60]⟩
  · exact ⟨(a,b),true,by ext <;> norm_num [sample,dirs,turn60]⟩
  · exact ⟨(a,b-1),false,by ext <;> norm_num [sample,dirs,turn60]⟩
  · exact ⟨(a+1,b),true,by ext <;> norm_num [sample,dirs,turn60]⟩

theorem center_formula {M w} (hp:IsPatch w M) (P:Face M→Point) (o:Point) (down:Bool)
    (V:Vertex M) (hV:V∈interiorVertices M):
    tripleCenter P o down V=if down then 3 • o-center3 P V else center3 P V-3 • o:=by
  obtain ⟨d,h0,h1,h2,_,eqn,_⟩:=triple hp V hV
  have ct:V.val.card=3:=by rw [eqn];simp [h0,h1,h2]
  cases down <;> simp [tripleCenter,sample,center3,sum_sub_distrib,ct]

theorem developed_vertices {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g):
    let M:=v.1.out.val
    ∃P:Face M→Point, ∃b:Fin M.size→ZMod 2,∃i:Fin M.size→ZMod 3,
      (∀d,¬outerVertex M d → b (M.turn d)=b d ∧ i (M.turn d)=i d+1) ∧
      (∀d∈innerMark M,b (M.flip d)=b d+1 ∧ i (M.flip d)=i d) ∧
      (∀d,¬outerVertex M d → P (incidentFace M d)-P (incidentFace M (M.flip d))=latticeVec (b d) (i d)) ∧
      Set.InjOn (center3 P) (interiorVertices M : Set (Vertex M)):=by
  classical
  obtain ⟨P,b,i,tt,rr,dd,_,count⟩:=cell_multiplicity hn rot v
  refine ⟨P,b,i,tt,rr,dd,?_⟩
  intro A hA B hB hab
  obtain ⟨o,down,ad⟩:=detect v.1.out.property P b i tt dd A hA
  have bd:tripleCenter P o down B=(1,1):=by
    rw [center_formula v.1.out.property P o down B hB,←hab,←center_formula v.1.out.property P o down A hA]
    exact ad
  exact (card_le_one.mp (count o down)) _ (mem_filter.mpr ⟨hA,ad⟩) _ (mem_filter.mpr ⟨hB,bd⟩)
end
end NanoconeFlow
#print axioms NanoconeFlow.developed_vertices
