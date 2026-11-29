import FaceParity
namespace NanoconeParity
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCore NanoconeCurvature NanoconeRimChords NanoconeInnerShell NanoconeRotation NanoconeRimEdges NanoconeSectors Finset Equiv
open private near from CorePerimeter
noncomputable section

def innerMark (M:MapData) : Finset (Fin M.size) := by
  classical
  exact univ.filter (fun d=>¬outerVertex M d ∧ ¬outerVertex M (M.flip d))

private theorem mark_flip {M w} (hp:IsPatch w M) (d) :
    d∈innerMark M ↔ M.flip d∈innerMark M := by
  simp [innerMark,(hp.1 d).1,and_comm]

private theorem rim_mark {M} {F} (hf:F∈rimFaces M) : F∩innerMark M=F∩innerDarts M := by
  classical
  ext d
  simp only [mem_inter,innerMark,innerDarts,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hd,he⟩
    exact ⟨hd,mem_biUnion.mpr ⟨F,hf,hd⟩,he⟩
  · rintro ⟨hd,_,he⟩;exact ⟨hd,he⟩

private theorem marks_even_iff {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1)
    (v:ConeCount.Symmetric.fixed n g) :
    let M:=v.1.out.val
    (∀ F∈orbits (face M),2∣(F∩innerMark M).card) ↔
    (∀ F∈rimFaces M, (F.card=5 ↔ (contacts M F).card=3)) := by
  classical
  let M:=v.1.out.val
  have hp:=v.1.out.property
  have rim (F) (hf:F∈rimFaces M) : (2∣(F∩innerMark M).card) ↔
      (F.card=5 ↔ (contacts M F).card=3) := by
    obtain ⟨len,num⟩:=face_data hn rot v F hf
    have typ:=hp.2.2.2.2.2.2.2.2.2.1 F (mem_filter.mp hf).1
    rw [rim_mark hf]
    change (contacts M F).card=2 ∨ (contacts M F).card=3 at len
    change (F∩innerDarts M).card=F.card-((contacts M F).card+2) at num
    omega
  constructor
  · intro H F hf
    exact (rim F hf).mp (H F (mem_erase.mp (mem_filter.mp hf).1).2)
  · intro H F hf
    change 2∣(F∩innerMark M).card
    by_cases out:F=outside M
    · have em:F∩innerMark M=∅ := by
        apply eq_empty_of_forall_notMem
        intro d hd
        obtain ⟨od,mk⟩:=mem_inter.mp hd
        have no:=((mem_filter.mp mk).2).1
        exact no ⟨d,out ▸ od,Perm.SameCycle.rfl⟩
      simp [em]
    by_cases rf:F∈rimFaces M
    · exact (rim F rf).mpr (H F rf)
    have insideF:F∈inside M := mem_erase.mpr ⟨out,hf⟩
    have cf:F∈core M:=mem_sdiff.mpr ⟨insideF,rf⟩
    have sub:F⊆innerMark M := by
      intro d hd
      exact mem_filter.mpr ⟨mem_univ _,near hp (mem_biUnion.mpr ⟨F,cf,hd⟩)⟩
    rw [inter_eq_left.mpr sub]
    obtain ⟨h,f,t,ord,ne⟩:=NanoconeMarkedRotation.fixed_class_lift hn rot v
    have sz:=hp.2.2.2.2.2.2.2.2.2.1 F insideF
    have six:F.card=6:=sz.resolve_left (fun five=>rf (mem_filter.mpr ⟨insideF,
      every_pentagon_on_rim hp f t (preserves_outside hn hp f t) ord ne F
        (mem_filter.mpr ⟨insideF,five⟩)⟩))
    rw [six];decide

/-- Alignment of the three rim pentagons with the three long contacts is
exactly the existence of a global vertex coloring which changes on all and
only physical edges whose two endpoints lie off the rim. -/
theorem aligned_coloring {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1)
    (v:ConeCount.Symmetric.fixed n g) :
    let M:=v.1.out.val
    (∀ F∈rimFaces M, (F.card=5 ↔ (contacts M F).card=3)) ↔
    ∃ col: Vertex M → Bit, ∀ d, col (vertex M d)-col (vertex M (M.flip d)) =
      if d∈innerMark M then 1 else 0 := by
  let hp:=v.1.out.property
  constructor
  · intro h; exact vertex_labels hp _ (mark_flip hp) ((marks_even_iff hn rot v).mpr h)
  · rintro ⟨c,h⟩
    exact (marks_even_iff hn rot v).mp (face_even hp _ (mark_flip hp) c h)

/-- At side three an aligned rim leaves either no face or the single hexagon
bounded by its six physical interface edges. -/
theorem aligned_three {g:Perm (Fin 3)} (rot:g*g≠1)
    (v:ConeCount.Symmetric.fixed 3 g)
    (aligned:∀ F∈rimFaces v.1.out.val, F.card=5 ↔ (contacts v.1.out.val F).card=3) :
    let M:=v.1.out.val
    core M=∅ ∨ core M={exposed (core M)} ∧ (exposed (core M)).card=6 := by
  classical
  let M:=v.1.out.val
  have hp:=v.1.out.property
  have allEven:=(marks_even_iff (by decide) rot v).mpr aligned
  have hist:=histogram (by decide) rot v
  let N (j:ℕ) := ((rimFaces M).filter fun F=>(F∩innerDarts M).card=j).card
  change (N 0=3 ∧ _ ∧ _) ∨ (N 0=0 ∧ N 1=6 ∧ _) at hist
  have pos:N 0>0 := by
    rcases hist with p|q
    · omega
    · obtain ⟨F,f⟩:=card_pos.mp (show 0 < ((rimFaces M).filter (fun F=>(F∩innerDarts M).card=1)).card from by change 0<N 1;omega)
      obtain ⟨rf,bad⟩:=mem_filter.mp f
      have e:=allEven F (mem_erase.mp (mem_filter.mp rf).1).2
      change 2 ∣ (F∩innerMark M).card at e
      rw [rim_mark rf,bad] at e
      omega
  obtain ⟨F,f⟩:=card_pos.mp pos
  obtain ⟨rf,pinch⟩:=mem_filter.mp f
  have lower:=three_double_edges (by decide) rot v rf pinch
  obtain ⟨len,divi,_⟩:=frontier_length (by decide) rot v
  change (frontier M).card+2*(doubledEdges M).card=6*(3-1) at len
  change 6 ∣ (frontier M).card at divi
  change 3≤(doubledEdges M).card at lower
  have options:(frontier M).card=0 ∨ (frontier M).card=6 := by omega
  rcases options with h|h
  · left; exact sdiff_eq_empty_iff_subset.mpr ((frontier_zero hp).mp h).le
  · right;exact fixed_six (by decide) rot v h

end
end NanoconeParity
#print axioms NanoconeParity.aligned_coloring

#print axioms NanoconeParity.aligned_three
