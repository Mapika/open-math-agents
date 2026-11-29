import PlanarCut
namespace NanoconeChordCycle
open OMA.S_oeis_a197988 NanoconePlanarCut Equiv
private theorem swap_bit : ∀ a b : Bit, a-b=b-a := by decide

def edgeOf {M : MapData} {w} (hp : IsPatch w M) (d : Fin M.size) : Edge M :=
  if h:d<M.flip d then ⟨d,h⟩ else ⟨M.flip d,by rw [(hp.1 d).1];have := (hp.1 d).2;omega⟩
private theorem grad_at {M w} (hp : IsPatch w M) (v : Vertex M → Bit) (d) :
    vgrad M v (edgeOf hp d)=v (vertex M d)-v (vertex M (M.flip d)) := by
  by_cases h:d<M.flip d
  · simp only [edgeOf,dif_pos h]; rfl
  · simp only [edgeOf,dif_neg h]; change _ - v (vertex M (M.flip (M.flip d))) = _
    rw [(hp.1 d).1];exact swap_bit _ _
private theorem face_at {M w} (hp : IsPatch w M) (f : Face M → Bit) (d) :
    fgrad M f (edgeOf hp d)=f (incidentFace M d)-f (incidentFace M (M.flip d)) := by
  by_cases h:d<M.flip d
  · simp only [edgeOf,dif_pos h]; rfl
  · simp only [edgeOf,dif_neg h]; change _ - f (incidentFace M (M.flip (M.flip d))) = _
    rw [(hp.1 d).1];exact swap_bit _ _
noncomputable def crosses {M w} (hp : IsPatch w M) (d : ℕ → Fin M.size) (k : ℕ) (e : Edge M) : Bit :=
  ∑ i∈Finset.range k, if e=edgeOf hp (d i) then 1 else 0

/-- Each edge of a closed dart walk changes a face coloring exactly its
traversal parity. The open-path hypothesis constrains endpoints as vertices,
so the last dart need not use the initial orientation. -/
theorem walk_coloring {M w} (hp : IsPatch w M) (d : ℕ → Fin M.size) (k : ℕ)
    (next : ∀ i<k, vertex M (M.flip (d i))=vertex M (d (i+1)))
    (close : vertex M (d k)=vertex M (d 0)) :
    ∃ f : Face M → Bit, ∀ b, f (incidentFace M b)-f (incidentFace M (M.flip b)) =
      crosses hp d k (edgeOf hp b) := by
  classical
  have cancel (v : Vertex M → Bit) (l) (hl : l≤k) :
      (∑ i∈Finset.range l,(v (vertex M (d i))-v (vertex M (M.flip (d i)))))=
      v (vertex M (d 0))-v (vertex M (d l)) := by
    induction l with
    | zero => simp
    | succ l ih => rw [Finset.sum_range_succ,ih (by omega),next l (by omega)];abel
  have even (v : Vertex M → Bit) : ∑ e, vgrad M v e * crosses hp d k e = 0 := by
    simp only [crosses,Finset.mul_sum]
    rw [Finset.sum_comm]
    have entry i : (∑ e : Edge M,vgrad M v e * (if e=edgeOf hp (d i) then 1 else 0))=
        v (vertex M (d i))-v (vertex M (M.flip (d i))) := by
      simp [mul_ite,grad_at]
    simp only [entry]
    rw [cancel v k (le_refl _),close,sub_self]
  obtain ⟨f,eqn⟩ := face_coloring hp _ even
  exact ⟨f,fun b => (face_at hp f b).symm.trans (eqn (edgeOf hp b)).symm⟩
end NanoconeChordCycle
#print axioms NanoconeChordCycle.walk_coloring
