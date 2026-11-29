import EarPentagons
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeChordCycle NanoconeRimChords Equiv
namespace NanoconeEar
noncomputable def localLevel {M : MapData} (f : Face M → Bit) (d : Fin M.size) :=
  ((orbit M.turn d) ∩ (selected f).biUnion id).card
private theorem flip_prev {M w} (_hp : IsPatch w M) (d) : M.turn.symm d=M.flip ((face M).symm d) := by
  apply M.turn.injective
  simp only [Equiv.apply_symm_apply]
  exact ((face M).apply_symm_apply d).symm
private theorem tp_distinct {M w} (hp : IsPatch w M) (d) : d≠M.turn d := by
  intro E
  have mem : d∈orbit M.turn d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
  have H := ((cyclic M.turn d).pow_apply_eq mem (n:=1)).1 (by simpa using E.symm)
  change degree M d ∣ 1 at H;rcases hp.2.2.2.2.2.2.2.2.1 d with h|⟨h,_⟩ <;> rw [h] at H <;> norm_num at H
private theorem td_distinct {M w} (hp : IsPatch w M) (d) : d≠M.turn.symm d := by
  intro E;exact tp_distinct hp d (by simpa using (congrArg M.turn E).symm)
private theorem arms (M : MapData) (d) (deg : degree M d=3) : M.turn d≠M.turn.symm d := by
  intro E
  have mem : d∈orbit M.turn d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
  have H := ((cyclic M.turn d).pow_apply_eq mem (n:=2)).1 (show (M.turn^2) d=d by rw [pow_two,Perm.mul_apply,E,Equiv.apply_symm_apply])
  change degree M d ∣ 2 at H;rw [deg] at H;norm_num at H
private theorem star2 {M w} (hp : IsPatch w M) (d) (deg : degree M d=2) : orbit M.turn d={d,M.turn d} := by
  symm;apply Finset.eq_of_subset_of_card_le
  · intro x hx;simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    rcases hx with rfl|rfl;exact Perm.SameCycle.rfl;exact Perm.SameCycle.rfl.apply_right
  · change degree M d ≤ _;simp [deg,tp_distinct hp d]
private theorem star3 {M w} (hp : IsPatch w M) (d) (deg : degree M d=3) : orbit M.turn d={d,M.turn d,M.turn.symm d} := by
  symm;apply Finset.eq_of_subset_of_card_le
  · intro x hx;simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    rcases hx with rfl|rfl|rfl;exact Perm.SameCycle.rfl;exact Perm.SameCycle.rfl.apply_right;exact Perm.SameCycle.rfl.symm_apply_right
  · change degree M d ≤ _;simp [deg,tp_distinct hp d,td_distinct hp d,arms M d deg]

/-- A vertex of degree two has one face corner other than the exterior;
a vertex of degree three has two, counted with their actual dart labels. -/
theorem outer_level {M w} (hp : IsPatch w M) (f : Face M → Bit) (d)
    (zero : f (incidentFace M d)=0) :
    localLevel f d = (if f (incidentFace M (M.flip d))=1 then 1 else 0) +
      (if degree M d=3 ∧ f (incidentFace M (M.flip ((face M).symm d)))=1 then 1 else 0) := by
  classical
  have mag : M.turn d∈(selected f).biUnion id ↔ f (incidentFace M (M.flip d))=1 := by rw [selected_dart,fturn hp]
  have prev : M.turn.symm d∈(selected f).biUnion id ↔ f (incidentFace M (M.flip ((face M).symm d)))=1 := by rw [selected_dart,flip_prev hp]
  have no : d∉(selected f).biUnion id := by rw [selected_dart,zero];decide
  rcases hp.2.2.2.2.2.2.2.2.1 d with deg|⟨deg,_⟩
  · rw [localLevel,star3 hp d deg]
    by_cases yes : f (incidentFace M (M.flip d))=1 <;> by_cases yes' : f (incidentFace M (M.flip ((face M).symm d)))=1 <;>
      simp [Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,mag,prev,no,yes,yes',deg,arms M d deg]
  · rw [localLevel,star2 hp d deg]
    by_cases yes : f (incidentFace M (M.flip d))=1 <;> simp [Finset.insert_inter_of_notMem,mag,no,yes,deg]

private theorem unary_bit : ∀ b : Bit, b=0 ∨ b=1 := by decide

theorem mixed_outer {M w} (hp : IsPatch w M) (f : Face M → Bit) {a k}
    (ha : a∈outside M) (ch : M.flip (M.turn a)=M.turn ((face M^k) a))
    (across : ∀ x, f (incidentFace M x)≠f (incidentFace M (M.flip x)) ↔ arcEdge hp a k x)
    {d} (mixed : localLevel f d=1 ∨ localLevel f d=2) : outerVertex M d := by
  classical
  by_contra notout
  have sameV {z} (hz : M.turn.SameCycle d z) : ¬outerVertex M z := by
    rintro ⟨p,ho,pz⟩;exact notout ⟨p,ho,pz.trans hz.symm⟩
  have diff (x) (h : arcEdge hp a k x) : outerVertex M x := by
    have on (i) : (face M^i) a∈outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.pow_right⟩
    rcases h with h|⟨i,hi,h⟩
    · rcases sameEdge hp h with rfl|rfl
      · exact ⟨_,on k,Perm.SameCycle.rfl.apply_right⟩
      · rw [←ch,(hp.1 _).1]; exact ⟨a,ha,Perm.SameCycle.rfl.apply_right⟩
    · rcases sameEdge hp h with rfl|rfl
      · exact ⟨_,on i,Perm.SameCycle.rfl⟩
      · refine ⟨_,on (i+1),?_⟩
        simp only [pow_succ',Perm.mul_apply,face];exact Perm.SameCycle.rfl.apply_left
  have same {z} (hz : M.turn.SameCycle d z) : f (incidentFace M z)=f (incidentFace M (M.turn z)) := by
    rw [fturn hp];by_contra H;exact sameV hz (diff z ((across z).1 H))
  have const {z} (hz : z∈orbit M.turn d) : f (incidentFace M d)=f (incidentFace M z) := by
    obtain ⟨i,rfl⟩ := (Finset.mem_filter.mp hz).2.exists_nat_pow_eq
    clear hz
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',Perm.mul_apply];exact ih.trans (same Perm.SameCycle.rfl.pow_right)
  have three : degree M d=3 := (hp.2.2.2.2.2.2.2.2.1 d).resolve_right (fun H => notout (by
    obtain ⟨r,hr,s⟩ := H.2;exact ⟨r,hr,s.symm⟩))
  rcases unary_bit (f (incidentFace M d)) with z|z
  · have empty : (orbit M.turn d ∩ (selected f).biUnion id)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr;intro x hx
      obtain ⟨inV,sel⟩ := Finset.mem_inter.mp hx
      exact zero_ne_one (z.symm.trans ((const inV).trans ((selected_dart f x).1 sel)))
    simp [localLevel,empty] at mixed
  · have sub : orbit M.turn d⊆(selected f).biUnion id := fun x hx => (selected_dart f _).2 ((const hx).symm.trans z)
    simp only [localLevel, Finset.inter_eq_left.mpr sub] at mixed
    change (degree M d=1 ∨ degree M d=2) at mixed;omega

theorem arc_level {M w} (hp : IsPatch w M) (f : Face M → Bit) {a k} (ha : a∈outside M)
    (hk : 0<k) (kl : k<(outside M).card) (bk : degree M ((face M^k) a)=3)
    (ext : f (incidentFace M a)=0)
    (rim : ∀ i<(outside M).card,f (incidentFace M (M.flip ((face M^i) a)))=if i<k then 1 else 0) :
    ∀ i<(outside M).card, localLevel f ((face M^i) a) =
      if i=0 ∨ i=k then 1 else if i<k then degree M ((face M^i) a)-1 else 0 := by
  let u i := (face M^i) a
  have out i : u i∈outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.pow_right⟩
  have zero i : f (incidentFace M (u i))=0 := (congrArg f (Subtype.ext (sameOrb _ (Perm.SameCycle.rfl.pow_left : (face M).SameCycle (u i) a)))).trans ext
  intro i hi
  change localLevel f (u i)=_
  rw [outer_level hp f _ (zero i),rim _ hi]
  rcases i with _|j
  · have prev : (face M).symm (u 0)=u ((outside M).card-1) := by
      apply (face M).injective;rw [Equiv.apply_symm_apply]
      have e : (face M^( (outside M).card-1+1)) a=a := by
        rw [show (outside M).card-1+1=(outside M).card by omega];exact (cyclic _ _).pow_card_apply ha
      simpa only [pow_succ',Perm.mul_apply,u,pow_zero,Perm.one_apply] using e.symm
    rw [prev,rim _ (by omega)];simp [hk,show ¬(outside M).card-1<k by omega]
  · have prev : (face M).symm (u (j+1))=u j := by simp [u,pow_succ',Perm.mul_apply]
    rw [prev,rim _ (by omega)]
    by_cases v : j+1=k
    · simp [v,show j<k by omega,bk,u]
    · rcases (hp.2.2.2.2.2.2.2.2.1 (u (j+1))) with deg|⟨deg,_⟩
      all_goals by_cases q : j+1<k
      all_goals simp [v,q,show (j<k) ↔ (j+1<k) by omega,deg,u] at *
end NanoconeEar
#print axioms NanoconeEar.arc_level
#print axioms NanoconeEar.mixed_outer
