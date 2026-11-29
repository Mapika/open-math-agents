import NearAxis

/-!
STATUS: PARTIAL. For McNeil's A198014, locate the three physical break-edges
in both orientations of the prescribed boundary word. Brinkmann and Van
Cleemput's pseudoconvex patch theory gives the general count 6−p and the
near-symmetric boundary. Here the break outside both marked flanks is the
unique edge reversed by the physical mirror.
-/
namespace NearBreaks
open OMA.S_oeis_a198014 Equiv
open scoped Pointwise
noncomputable section

private theorem len_side (s : ℕ) : (side s).length = 2*s+1 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [side,List.replicate_succ,Nat.mul_succ] at ih ⊢; omega

private theorem len_word (n : ℕ) : (boundary n).length=6*n+7 := by
  simp [boundary,len_side]; omega

private theorem alternating (n j : ℕ) :
    ((List.replicate n [2,3]).flatten : List ℕ)[j]? = some 2 ↔ j<2*n ∧ j%2=0 := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    cases j with
    | zero => simp [List.replicate_succ]
    | succ j =>
      cases j with
      | zero => simp [List.replicate_succ]
      | succ j => simp [List.replicate_succ,ih]; omega

private theorem at_side (s j : ℕ) : (side s)[j]?=some 2 ↔ j<2*s+1 ∧ (j=0 ∨ j%2=1) := by
  cases j <;> simp [side,alternating]
  omega

private def two (n j : ℕ) : Prop :=
  (j<2*n+1 ∧ (j=0 ∨ j%2=1)) ∨
  (2*n+1≤j ∧ j<4*n+4 ∧ (j=2*n+1 ∨ j%2=0)) ∨
  (4*n+4≤j ∧ j<6*n+7 ∧ (j=4*n+4 ∨ j%2=1))

private theorem at_word (n j : ℕ) : (boundary n)[j]?=some 2 ↔ two n j := by
  simp only [boundary,List.getElem?_append,List.length_append,len_side]
  split <;> (try split) <;> simp only [at_side,two] <;> omega

private def next (n j : ℕ) := if j+1=6*n+7 then 0 else j+1

private theorem in_word (n j : ℕ) (hj : j<6*n+7) :
    (boundary n)[j]?=some 2 ∧ (boundary n)[next n j]?=some 2 ↔
    j=0 ∨ j=2*n+1 ∨ j=4*n+4 := by
  rw [at_word,at_word]
  unfold next two
  split <;> omega

private theorem in_reverse (n j : ℕ) (hj : j<6*n+7) :
    (boundary n).reverse[j]?=some 2 ∧ (boundary n).reverse[next n j]?=some 2 ↔
    j=6*n+5 ∨ j=4*n+4 ∨ j=2*n+1 := by
  have hn : next n j < 6*n+7 := by unfold next; split <;> omega
  rw [List.getElem?_reverse (len_word n ▸ hj),List.getElem?_reverse (len_word n ▸ hn),len_word,
    at_word,at_word]
  unfold next two
  split <;> omega

private theorem rimCycle (M : MapData) : (face M).IsCycleOn (outside M) := by
  let f := face M
  have mem u : u ∈ outside M ↔ f.SameCycle M.root u := by simp [outside,OMA.S_oeis_a198014.orbit,f]
  refine ⟨⟨fun _ hu => (mem _).2 ((mem _).1 hu).apply_right,f.injective.injOn,
    ?_⟩,fun _ ha _ hb => ((mem _).1 ha).symm.trans ((mem _).1 hb)⟩
  intro y hy
  exact ⟨f.symm y,(mem _).2 <| ((mem _).1 hy).symm_apply_right,f.apply_symm_apply y⟩

/-- A break-edge has degree two at both physical endpoints. -/
def IsBreak (M : MapData) (e : Fin M.size) : Prop :=
  degree M e=2 ∧ degree M (M.flip e)=2

private theorem second_degree (M : MapData) (d : Fin M.size) :
    degree M (M.flip d) = degree M (face M d) := by
  unfold degree
  apply congrArg Finset.card
  ext x
  exact (Finset.mem_filter.trans ((and_iff_right (Finset.mem_univ _)).trans
    (Perm.sameCycle_apply_left (f:=M.turn) (x:=M.flip d) (y:=x)).symm)).trans
      ((and_iff_right (Finset.mem_univ _)).symm.trans Finset.mem_filter.symm)

theorem indexed {n} {M : MapData} (hp : IsPatch (boundary n) M) (d : Fin M.size)
    (hd : d∈outside M) (cal : boundaryWord M d=boundary n ∨ boundaryWord M d=(boundary n).reverse)
    (j : ℕ) (hj : j<6*n+7) :
    IsBreak M ((face M^j) d) ↔
      if boundaryWord M d=boundary n then j=0 ∨ j=2*n+1 ∨ j=4*n+4
      else j=6*n+5 ∨ j=4*n+4 ∨ j=2*n+1 := by
  classical
  have L := NearMirror.outside_length hp
  have hn : next n j < 6*n+7 := by unfold next; split <;> omega
  have value (i : ℕ) (hi : i<6*n+7) : (boundaryWord M d)[i]?=some (degree M ((face M^i) d)) := by
    simp [boundaryWord,List.getElem?_range (L ▸ hi : i < (outside M).card)]
  have step : (face M^(next n j)) d=face M ((face M^j) d) := by
    unfold next
    split
    · rename_i h
      have cyc := (rimCycle M).pow_card_apply hd
      rw [L,←h,pow_succ',Perm.mul_apply] at cyc
      simpa using cyc.symm
    · rw [pow_succ',Perm.mul_apply]
  have bij : IsBreak M ((face M^j) d) ↔
      (boundaryWord M d)[j]?=some 2 ∧ (boundaryWord M d)[next n j]?=some 2 := by
    simp only [IsBreak,second_degree,value j hj,value _ hn,step,Option.some.injEq]
  rw [bij]
  split
  · rename_i h; rw [h]; exact in_word n j hj
  · rename_i h; rw [cal.resolve_left h]; exact in_reverse n j hj

theorem all_breaks {n} {M : MapData} (hp : IsPatch (boundary n) M) (d : Fin M.size)
    (hd : d∈outside M) (cal : boundaryWord M d=boundary n ∨ boundaryWord M d=(boundary n).reverse)
    (e : Fin M.size) (he : e∈outside M) : IsBreak M e ↔
      e=((face M)^NearAxis.first (M:=M) n d) d ∨ e=((face M)^NearAxis.second (M:=M) n d) d ∨
      e=((face M)^NearAxis.axisIndex (M:=M) n d) d := by
  classical
  obtain ⟨j,hj,rfl⟩ := (rimCycle M).exists_pow_eq hd he
  have L := NearMirror.outside_length hp
  rw [L] at hj
  have inj (t : ℕ) (ht : t<6*n+7) : ((face M)^j) d=((face M)^t) d ↔ j=t := by
    rw [(rimCycle M).pow_apply_eq_pow_apply hd,L]
    simp [Nat.ModEq,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt ht]
  rw [indexed hp d hd cal j hj]
  simp only [NearAxis.first,NearAxis.second,NearAxis.axisIndex,len_word]
  split
  · rw [inj 0 (by omega),inj _ (by omega),inj _ (by omega)]
  · rw [inj _ (by omega),inj _ (by omega),inj _ (by omega)]
    omega

private theorem distinct_positions {n} {M : MapData} (hp : IsPatch (boundary n) M)
    (d : Fin M.size) (hd : d∈outside M) :
    let Z (i : ℕ) := ((face M)^i) d
    let A := NearAxis.first (M:=M) n d
    let B := NearAxis.second (M:=M) n d
    let T := NearAxis.axisIndex (M:=M) n d
    Z A ≠ Z B ∧ Z T ≠ Z A ∧ Z T ≠ Z B := by
  classical
  dsimp only
  have L := NearMirror.outside_length hp
  have neq (i j : ℕ) (hi : i<6*n+7) (hj : j<6*n+7) (hij : i≠j) :
      ((face M)^i) d ≠ ((face M)^j) d := by
    intro H
    have hmod := ((rimCycle M).pow_apply_eq_pow_apply hd).1 H
    rw [L] at hmod
    exact hij (hmod.eq_of_lt_of_lt hi hj)
  refine ⟨neq _ _ ?_ ?_ ?_,neq _ _ ?_ ?_ ?_,neq _ _ ?_ ?_ ?_⟩ <;>
    by_cases f : boundaryWord M d=boundary n <;>
    simp [NearAxis.axisIndex,NearAxis.first,NearAxis.second,len_word,f] <;> omega

/-- In the prescribed three-pentagon boundary the three distinct break-edges
are counted once each by their unique exterior darts. -/
theorem card_breaks {n} {M : MapData} (hp : IsPatch (boundary n) M) :
    ((outside M).filter (fun e => degree M e=2 ∧ degree M (M.flip e)=2)).card = 3 := by
  classical
  obtain ⟨d,hd,cal⟩ := hp.2.2.2.2.2.2.2.2.2.2.2.2
  let Z (i : ℕ) := ((face M)^i) d
  let A := NearAxis.first (M:=M) n d
  let B := NearAxis.second (M:=M) n d
  let T := NearAxis.axisIndex (M:=M) n d
  have onrim (i : ℕ) : Z i ∈ outside M :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2.pow_right⟩
  have set_eq : (outside M).filter (fun e => degree M e=2 ∧ degree M (M.flip e)=2) =
      {Z A, Z B, Z T} := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    by_cases he : e∈outside M
    · simpa [he,IsBreak,Z,A,B,T] using all_breaks hp d hd cal e he
    · have h (i : ℕ) : e ≠ Z i := fun e' => he (e' ▸ onrim i)
      simp [he,h]
  obtain ⟨ab,ta,tb⟩ := distinct_positions hp d hd
  change Z A ≠ Z B at ab
  change Z T ≠ Z A at ta
  change Z T ≠ Z B at tb
  rw [set_eq]
  simp [ab,ta.symm,tb.symm]

/-- For each actual mirror, its axis is characterized intrinsically by its
two degree-two endpoints and its exclusion from the two marked flank edges. -/
theorem remaining_break {n} (c : Classes (boundary n)) (h : Perm (Fin c.out.val.size))
    (hh : NearMirror.IsFlankMirror c h) (e : Fin c.out.val.size) (he : e ∈ outside c.out.val) :
    h e = c.out.val.flip e ↔ IsBreak c.out.val e ∧
      e ∉ ConeCount.NearSymmetric.corners n c 0 ∧ e ∉ ConeCount.NearSymmetric.corners n c 1 := by
  classical
  let M := c.out.val
  have ex : ∃ z ∈ outside M, boundaryWord M z=boundary n ∨ boundaryWord M z=(boundary n).reverse :=
    c.out.property.2.2.2.2.2.2.2.2.2.2.2.2
  let d := Classical.choose ex
  obtain ⟨hd,cal⟩ := Classical.choose_spec ex
  let Z (i : ℕ) := ((face M)^i) d
  let A := NearAxis.first (M:=M) n d
  let B := NearAxis.second (M:=M) n d
  let T := NearAxis.axisIndex (M:=M) n d
  have sides0 : ConeCount.NearSymmetric.corners n c 0 = {Z A,M.flip (Z A)} := by
    simp [ConeCount.NearSymmetric.corners,Z,A,NearAxis.first,M,d]
  have sides1 : ConeCount.NearSymmetric.corners n c 1 = {Z B,M.flip (Z B)} := by
    simp [ConeCount.NearSymmetric.corners,Z,B,NearAxis.second,M,d]
  let hM : Perm (Fin M.size) := h
  have exedge : hM • ({Z A,M.flip (Z A)} : Set _) = {Z B,M.flip (Z B)} := by
    rw [←sides0,←sides1]
    simpa using hh.2.2 (0:Fin 2)
  have cen := NearAxis.axis_at c.out.property d hd cal h
    (Subgroup.mem_centralizer_singleton_iff.mp hh.1.1.1) hh.2.1 exedge e he
  have listed := all_breaks c.out.property d hd cal e he
  have mem_at (i : ℕ) : e ∈ ({Z i,M.flip (Z i)} : Set _) ↔ e=Z i := by
    have onrim : Z i ∈ outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2.pow_right⟩
    have different : e ≠ M.flip (Z i) := fun eqn => NearMirror.flip_not_outside c.out.property onrim (eqn ▸ he)
    simp [different]
  have sep : Z T ≠ Z A ∧ Z T ≠ Z B := (distinct_positions c.out.property d hd).2
  rw [sides0,sides1,mem_at,mem_at]
  change h e=M.flip e ↔ IsBreak M e ∧ e≠Z A ∧ e≠Z B
  change h e=M.flip e ↔ e=Z T at cen
  change IsBreak M e ↔ e=Z A ∨ e=Z B ∨ e=Z T at listed
  rw [cen,listed]
  grind only

#print axioms indexed
#print axioms all_breaks
#print axioms card_breaks
#print axioms remaining_break
end
end NearBreaks
