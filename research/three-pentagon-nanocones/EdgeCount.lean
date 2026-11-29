import DoubleEdges

namespace NanoconeSectors
open OMA.S_oeis_a197988 NanoconeInnerShell NanoconeRimChords Equiv
noncomputable section

/-- The underlying unoriented edges of the inner sides of physical rim faces. -/
def innerEdges (M : MapData) : Finset (Finset (Fin M.size)) :=
  (innerDarts M).image fun x => {x,M.flip x}

private theorem doubled_sub (M : MapData) : doubledEdges M ⊆ innerEdges M := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_image.mpr ⟨x,(Finset.mem_filter.mp hx).1,rfl⟩

/-- Every retained edge contributes one dart, with one extra exactly when the other
orientation also lies on a rim face. -/
theorem edge_count {M w} (hp:IsPatch w M) :
    (innerEdges M).card + (doubledEdges M).card = (innerDarts M).card := by
  classical
  let pair (x : Fin M.size) : Finset (Fin M.size) := {x,M.flip x}
  have iff_pair (x y) : pair y=pair x ↔ y=x ∨ y=M.flip x := by
    constructor
    · intro e
      have hy:y∈pair x:= e ▸ Finset.mem_insert_self _ _
      simpa [pair] using hy
    · rintro (rfl|rfl)
      · rfl
      · simp [pair,(hp.1 _).1,Finset.pair_comm]
  have fiber (e) (he : e∈innerEdges M) :
      ((innerDarts M).filter (fun y=>pair y=e)).card = 1+(if e∈doubledEdges M then 1 else 0) := by
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp he
    change ((innerDarts M).filter (fun y=>pair y=pair x)).card=1+(if pair x∈doubledEdges M then 1 else 0)
    have double_iff : pair x∈doubledEdges M ↔ M.flip x∈innerDarts M := by
      constructor
      · intro h
        obtain ⟨y,hy,eqn⟩:=Finset.mem_image.mp h
        rcases (iff_pair x y).mp eqn with rfl | rfl
        · exact (Finset.mem_filter.mp hy).2
        · exact (Finset.mem_filter.mp hy).1
      · intro h
        exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩,rfl⟩
    by_cases h : M.flip x∈innerDarts M
    · have eqn : ((innerDarts M).filter (fun y=>pair y=pair x))=pair x := by
        ext y
        simp only [Finset.mem_filter,iff_pair,pair,Finset.mem_insert,Finset.mem_singleton]
        exact ⟨And.right,fun z=>⟨z.elim (fun e=>e.symm ▸ hx) (fun e=>e.symm ▸ h),z⟩⟩
      rw [eqn,if_pos (double_iff.mpr h)]
      simp [pair,Finset.card_insert_of_notMem,(hp.1 x).2.symm]
    · have eqn : ((innerDarts M).filter (fun y=>pair y=pair x))={x} := by
        ext y
        simp only [Finset.mem_filter,iff_pair,Finset.mem_singleton]
        exact ⟨fun ⟨hy,z⟩ => z.resolve_right (fun e=>h (e ▸ hy)),fun e=>⟨e.symm ▸ hx,Or.inl e⟩⟩
      rw [eqn,if_neg (fun z=>h (double_iff.mp z))]
      simp
  conv_rhs => rw [Finset.card_eq_sum_card_image pair (innerDarts M)]
  change _ = ∑ e∈innerEdges M, _
  rw [Finset.sum_congr rfl fiber,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.inter_eq_right.mpr (doubled_sub M)]
  simp

theorem pinched_card {g : Perm (Fin 3)} {n} (hn : 2≤n) (rot:g*g≠1)
    (v:ConeCount.Symmetric.fixed n g) {F} (rF:F∈rimFaces v.1.out.val)
    (empty : (F ∩ innerDarts v.1.out.val).card=0) :
    (innerEdges v.1.out.val).card + 3 ≤ 6*(n-1) := by
  have a:=edge_count v.1.out.property
  rw [inner_card (by omega) rot v] at a
  have b:=three_double_edges hn rot v rF empty
  omega

/-- At side two every such edge occurs on two sides in the aligned case. -/
theorem pinched_two {g : Perm (Fin 3)} (rot:g*g≠1) (v:ConeCount.Symmetric.fixed 2 g)
    {F} (rF:F∈rimFaces v.1.out.val) (empty : (F ∩ innerDarts v.1.out.val).card=0) :
    innerEdges v.1.out.val=doubledEdges v.1.out.val ∧ (innerEdges v.1.out.val).card=3 := by
  have a:=pinched_card (by decide) rot v rF empty
  have b:=three_double_edges (by decide) rot v rF empty
  have c:=Finset.card_le_card (doubled_sub v.1.out.val)
  exact ⟨(Finset.eq_of_subset_of_card_le (doubled_sub _) (by omega)).symm,by omega⟩
end
end NanoconeSectors
#print axioms NanoconeSectors.pinched_card
#print axioms NanoconeSectors.pinched_two
