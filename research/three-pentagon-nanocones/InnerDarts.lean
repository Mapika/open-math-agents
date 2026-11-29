import FixedShell
/-! Physical dart count on the inner sides of rotation-invariant first-shell faces. -/
namespace NanoconeInnerShell
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts NanoconeRimChords Equiv
noncomputable section
theorem own {k} (p : Perm (Fin k)) (d) : d∈orbit p d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
private theorem same_face {M : MapData} {F d e} (hf : F∈orbits (face M)) (hd:d∈F) (s:(face M).SameCycle d e) : e∈F := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hf
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2.trans s⟩
theorem radial_off {M w} (hp : IsPatch w M) {d} (hd : d∈outside M) (t : degree M d=3) :
    M.flip (M.turn d)∉outside M := by
  intro H
  have clos : face M (M.flip (M.turn d))=M.turn (M.turn d) := by simp [face,Perm.mul_apply,(hp.1 _).1]
  have s := (Finset.mem_filter.mp H).2.apply_right
  rw [clos] at s
  have E := hp.2.2.2.2.2.2.2.1 d _ ((Finset.mem_filter.mp hd).2.symm.trans s) Perm.SameCycle.rfl.apply_right.apply_right
  have L := ((NanoconeEar.cyclic M.turn d).pow_apply_eq (own _ _) (n:=2)).1 (by simpa [pow_two] using E.symm)
  change degree M d∣2 at L;rw [t] at L;norm_num at L


theorem spoke_at_vertex {M w} (hp : IsPatch w M) {x} (outer : outerVertex M x)
    (xin : x∉outside M) (xout : M.flip x∉outside M) :
    ∃ a∈outside M, degree M a=3 ∧ x=M.turn a := by
  obtain ⟨a,ha,va⟩ := outer
  have cyc := NanoconeEar.cyclic M.turn a
  have ar : a∈orbit M.turn a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
  obtain ⟨i,hi,eqn⟩ := cyc.exists_pow_eq ar (Finset.mem_filter.mpr ⟨Finset.mem_univ _,va⟩)
  change i<degree M a at hi
  have not_last : M.turn x≠a := by
    intro bad
    have edge : face M (M.flip x)=a := by simp [face,Perm.mul_apply,(hp.1 x).1,bad]
    have insideD : (face M).symm a∈outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.symm_apply_right⟩
    rw [←edge,Equiv.symm_apply_apply] at insideD;exact xout insideD
  have excludes : i+1≠degree M a := by
    intro z;apply not_last;rw [←eqn];have C := cyc.pow_card_apply ar;change (M.turn^degree M a) a=a at C;simpa only [←z,pow_succ',Perm.mul_apply] using C
  have iz : i≠0 := by rintro rfl;simp only [pow_zero,Perm.one_apply] at eqn;exact xin (eqn ▸ ha)
  rcases hp.2.2.2.2.2.2.2.2.1 a with deg|⟨deg,_⟩
  · have : i=1 := by omega
    exact ⟨a,ha,deg,by simpa [this] using eqn.symm⟩
  · omega

/-- Each retained dart of a shell face has both vertices strictly interior.
An interior edge shared by two rim faces contributes one dart for each face. -/
def innerDarts (M : MapData) : Finset (Fin M.size) := by
  classical
  exact ((rimFaces M).biUnion id).filter (fun d => ¬outerVertex M d ∧ ¬outerVertex M (M.flip d))

theorem inner_card {n} (hn : 0<n) {g : Perm (Fin 3)} (rot:g*g≠1)
    (v:ConeCount.Symmetric.fixed n g) : (innerDarts v.1.out.val).card=6*(n-1) := by
  classical
  let M:=v.1.out.val
  have hp : IsPatch (boundary n) M:=v.1.out.property
  obtain ⟨noc,nt,pt,ht,_⟩ := NanoconeFixedShell.marked hn rot v
  change ∀x, ¬chord M x at noc
  let R:=rimFaces M
  let T:=R.biUnion id
  let O:=outside M
  let A:=O.image M.flip
  let B:=(cubic M).image M.turn
  let C:=B.image M.flip
  let U:=(A∪B)∪C
  have ou : O.card=3*(2*n+1) := outside_length hp
  have tc : (cubic M).card=3*n := cubic_count hp
  have sub : R ⊆ inside M := fun F hF => (Finset.mem_filter.mp hF).1
  have rdis : (R : Set (Finset (Fin M.size))).PairwiseDisjoint id := by
    intro F HF G HG ne;apply Finset.disjoint_left.mpr;intro x xF xG
    exact ne ((NanoconeEar.face_of_mem (Finset.mem_erase.mp (sub HF)).2 xF).symm.trans
      (NanoconeEar.face_of_mem (Finset.mem_erase.mp (sub HG)).2 xG))
  have tv : T.card=15+6*(3*n-3) := by
    change (R.biUnion id).card=_
    rw [Finset.card_biUnion rdis]
    simp only [id_eq]
    have split := Finset.sum_filter_add_sum_filter_not R (fun F=>F.card=5) (fun F=>F.card)
    rw [←split]
    have P : (∑ F ∈ R.filter (fun F=>F.card=5), F.card) = ∑ _F ∈ R.filter (fun F=>F.card=5), 5 := Finset.sum_congr rfl (fun F hF => (Finset.mem_filter.mp hF).2)
    have H := Finset.sum_congr (s₁:=R.filter fun F=>¬F.card=5) rfl (fun F hF =>
      (hp.2.2.2.2.2.2.2.2.2.1 F (sub (Finset.mem_filter.mp hF).1)).resolve_left (Finset.mem_filter.mp hF).2)
    rw [P,H]
    have e : (R.filter fun F=>¬F.card=5)=(R.filter fun F=>F.card=6) := by
      apply Finset.filter_congr; intro F hF
      have z:=hp.2.2.2.2.2.2.2.2.2.1 F (sub hF);omega
    change (R.filter (fun F=>F.card=5)).card=3 at pt
    change (R.filter (fun F=>F.card=6)).card=3*n-3 at ht
    rw [e]
    simp [pt,ht,Nat.mul_comm]
  have orbit_of_rim {x} (hx : x∈O) : orbit (face M) (M.flip x)∈R := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩,x,hx,own _ _⟩
    intro eqn;exact flip_not_outside hp hx (eqn ▸ own (face M) (M.flip x))
  have addA : A⊆T := by
    intro y hy;obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_biUnion.mpr ⟨_,orbit_of_rim hx,own _ _⟩
  have faceIn {x y} (hx : x∈T) (same : (face M).SameCycle x y) : y∈T := by
    obtain ⟨F,hF,inF⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨F,hF,same_face (Finset.mem_erase.mp (sub hF)).2 inF same⟩
  have addB : B⊆T := by
    intro y hy;obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hy
    have s : M.flip d∈T := addA (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hd).1)
    have E : face M (M.flip d)=M.turn d := by simp [face,Perm.mul_apply,(hp.1 _).1]
    exact faceIn s (E ▸ Perm.SameCycle.rfl.apply_right)
  have addC : C⊆T := by
    intro y hy;obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy;obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    have dd := (Finset.mem_filter.mp hd).2
    have e := (NanoconeEar.cyclic M.turn d).pow_card_apply (own M.turn d)
    change (M.turn^degree M d) d=d at e
    rw [dd] at e
    have e3 : M.turn (M.turn (M.turn d))=d := e
    have pre : M.flip ((face M).symm d)=M.turn (M.turn d) := by
      apply M.turn.injective
      exact ((face M).apply_symm_apply d).trans e3.symm
    have rim : (face M).symm d∈O := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.symm_apply_right⟩
    have val := addA (Finset.mem_image_of_mem _ rim)
    rw [pre] at val
    apply faceIn val
    have step : face M (M.flip (M.turn d))=M.turn (M.turn d) := by simp [face,Perm.mul_apply,(hp.1 _).1]
    rw [←step];exact Perm.SameCycle.rfl.apply_left
  have dAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr;intro z hA hB
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hB;obtain ⟨a,ha,eqn⟩ := Finset.mem_image.mp hA
    exact radial_off hp (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2 (by rw [←eqn,(hp.1 _).1];exact ha)
  have dAC : Disjoint A C := by
    apply Finset.disjoint_left.mpr;intro z hA hC
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hC;obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a,ha,E⟩ := Finset.mem_image.mp hA
    exact NanoconeEar.not_outer hp (Finset.mem_filter.mp hd).1 ((M.flip.injective E) ▸ ha)
  have dBC : Disjoint B C := by
    apply Finset.disjoint_left.mpr;intro z hB hC
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hB;obtain ⟨x,hx,E⟩ := Finset.mem_image.mp hC;obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    have dOut := (Finset.mem_filter.mp hd).1;have eOut := (Finset.mem_filter.mp he).1
    have rev : M.flip (M.turn d)=M.turn e := by rw [←E,(hp.1 _).1]
    exact noc (M.turn d) ⟨⟨d,dOut,Perm.SameCycle.rfl.apply_right⟩,⟨e,eOut,rev.symm ▸ Perm.SameCycle.rfl.apply_right⟩,
      NanoconeEar.not_outer hp dOut,rev ▸ NanoconeEar.not_outer hp eOut⟩

  have bc : B.card=3*n := (Finset.card_image_of_injective _ M.turn.injective).trans tc
  have ac : A.card=3*(2*n+1) := (Finset.card_image_of_injective _ M.flip.injective).trans ou
  have cc : C.card=3*n := (Finset.card_image_of_injective _ M.flip.injective).trans bc
  have us : U⊆T := Finset.union_subset (Finset.union_subset addA addB) addC
  have uc : U.card = 12*n+3 := by
    change ((A∪B)∪C).card=_
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dAC,dBC⟩),Finset.card_union_of_disjoint dAB,ac,bc,cc]
    omega
  have characterize (z : Fin M.size) (hT:z∈T) : z∈U ↔ outerVertex M z ∨ outerVertex M (M.flip z) := by
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h|h
      · rcases Finset.mem_union.mp h with h|h
        · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
          exact Or.inr ⟨x,hx,(hp.1 x).1.symm ▸ Perm.SameCycle.rfl⟩
        · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
          exact Or.inl ⟨x,(Finset.mem_filter.mp hx).1,Perm.SameCycle.rfl.apply_right⟩
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h;obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        exact Or.inr ⟨x,(Finset.mem_filter.mp hx).1,((hp.1 _).1).symm ▸ Perm.SameCycle.rfl.apply_right⟩
    · intro h
      have out : z∉O := fun o=>NanoconeCurvature.not_outer sub o hT
      by_cases f : M.flip z∈O
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,f,(hp.1 _).1⟩))
      rcases h with left|right
      · obtain ⟨d,od,cub,rfl⟩ := spoke_at_vertex hp left out f
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨od,cub⟩)))
      · obtain ⟨d,od,cub,h⟩ := spoke_at_vertex hp right f (by simpa [(hp.1 _).1] using out)
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨od,cub⟩),?_⟩)
        rw [←h,(hp.1 _).1]
  have diff : innerDarts M=T \ U := by
    ext x
    simp only [innerDarts,Finset.mem_filter,Finset.mem_sdiff]
    change (x∈T ∧ _) ↔ (x∈T ∧ _)
    by_cases hT : x∈T
    · simp [hT,characterize x hT,not_or]
    · simp [hT]
  change (innerDarts M).card=_
  rw [diff,Finset.card_sdiff_of_subset us,tv,uc]
  omega
end
end NanoconeInnerShell
#print axioms NanoconeInnerShell.inner_card
