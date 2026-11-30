import CenterInjective
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconeRotation NanoconeCore NanoconePlanarCut NanoconeRimChords NanoconeRimOffsets NanoconeSectors NanoconeParity NanoconeDevelopment Equiv Finset
noncomputable section
def spin (h:ℕ) (a:Point):Point:=turn60^[h] a
private theorem spin_sub (h:ℕ) (a b:Point):spin h (a-b)=spin h a-spin h b:=by
  induction h with
  | zero=>rfl
  | succ j ih=>
    simp only [spin,Function.iterate_succ_apply'] at ih ⊢
    rw [ih]
    ext <;> simp only [turn60,Prod.fst_sub,Prod.snd_sub] <;> ring
private theorem spin_zero (j:ℕ):spin j 0=0:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    simp only [spin,Function.iterate_succ_apply'] at ih ⊢
    rw [ih];rfl

private theorem bases : ∀ h:Fin 6,∀ b:ZMod 2,∀ i:ZMod 3,
    spin h.val (latticeVec b i)=latticeVec (b+h.val) (i+2*h.val) :=by decide
private theorem normalize : ∀b:ZMod 2,∀i:ZMod 3,∃h:Fin 6,
    -latticeVec (b+h.val) (i+2*h.val)=(1,0):=by decide

theorem normal_chart {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g)
    (anchor:Fin v.1.out.val.size):
    let M:=v.1.out.val
    ∃P:Face M→Point,∃b:Fin M.size→ZMod 2,∃i:Fin M.size→ZMod 3,
      (∀d,¬outerVertex M d → b (M.turn d)=b d ∧ i (M.turn d)=i d+1) ∧
      (∀d∈innerMark M,b (M.flip d)=b d+1 ∧ i (M.flip d)=i d) ∧
      (∀d,¬outerVertex M d → P (incidentFace M d)-P (incidentFace M (M.flip d))=latticeVec (b d) (i d)) ∧
      P (incidentFace M anchor)=0 ∧ -latticeVec (b anchor) (i anchor)=(1,0):=by
  obtain ⟨P,b,i,tt,rr,dd,unit,cells⟩:=cell_multiplicity hn rot v
  obtain ⟨h,base⟩:=normalize (b anchor) (i anchor)
  let p (F:Face v.1.out.val):=spin h.val (P F-P (incidentFace v.1.out.val anchor))
  refine ⟨p,fun d=>b d+h.val,fun d=>i d+2*h.val,?_,?_,?_,?_,base⟩
  · intro d hd
    obtain ⟨hb,hi⟩:=tt d hd
    dsimp only;rw [hb,hi];constructor <;> abel
  · intro d hd
    obtain ⟨hb,hi⟩:=rr d hd
    dsimp only;rw [hb,hi];constructor <;> abel
  · intro d hd
    dsimp only [p];rw [←spin_sub,←bases h,←dd _ hd]
    congr 1;abel
  · simp only [p,sub_self,spin_zero]
end
end NanoconeFlow
#print axioms NanoconeFlow.normal_chart
