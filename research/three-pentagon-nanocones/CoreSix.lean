import CorePerimeter
namespace NanoconeCore
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCurvature NanoconeRimChords NanoconeInnerShell NanoconeSectors NanoconeRotation Finset Equiv
open private coreSub from CoreRank
open private near rim_iff reverse_inner reverse_exposed from CorePerimeter
open private around from Curvature
noncomputable section

/-- In any physical patch, if each bounded face beyond the rim is a hexagon,
a six-edge interface is exactly the boundary of one remaining face. -/
theorem perimeter_six {M w} (hp:IsPatch w M)
    (hex : ∀ F∈core M, F.card=6) (per : (frontier M).card=6) :
    core M={exposed (core M)} ∧ (exposed (core M)).card=6 := by
  classical
  let S:=core M
  let B:=exposed S
  have bsize:B.card=6:=(exposed_frontier hp).trans per
  obtain ⟨x,hx⟩:=card_pos.mp (by omega:0<B.card)
  have nS:S.Nonempty := by
    obtain ⟨F,f,_⟩:=mem_biUnion.mp (mem_sdiff.mp hx).1;exact ⟨F,f⟩
  have eu:=core_euler hp nS
  have c:=curvature (coreSub M) hp
  have p0:pent S=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem (fun F hf=>by
    have h:=hex F (mem_filter.mp hf).1
    have k:=(mem_filter.mp hf).2
    omega))
  have len : B.card = countLevel M S 1+countLevel M S 2:=exposed_count hp (coreSub M)
  change (pent S:ℤ) + countLevel M S 1 - countLevel M S 2 = 6*((vertices M S).card-((edges M S).card:ℤ)+S.card) at c
  change (edges M S).card+1≤(vertices M S).card+S.card at eu
  have no2 : countLevel M S 2 = 0 := by omega
  have closed (d) (hd:d∈B) : face M d∈B := by
    obtain ⟨h,hn⟩:=mem_sdiff.mp hd
    have rev:M.flip d∉darts S:=fun h'=>hn (mem_filter.mpr ⟨h,h'⟩)
    have next:=face_step (coreSub M) h
    refine mem_sdiff.mpr ⟨next,?_⟩
    intro bad
    have q: M.flip (face M d)∈darts S:=(mem_filter.mp bad).2
    have yes:M.turn (face M d)∈darts S:=(around (coreSub M) hp _).mp q
    have degree3: degree M (M.flip d)=3 := by
      rcases hp.2.2.2.2.2.2.2.2.1 (M.flip d) with dd|⟨_,a,oa,sa⟩
      · exact dd
      · exact False.elim ((near hp h).2 ⟨a,oa,sa.symm⟩)
    have two:=level_three S (M.flip d) degree3
    change M.turn (M.flip d)∈darts S at next
    change M.turn (M.turn (M.flip d))∈darts S at yes
    simp [rev,next,yes] at two
    have mem:orbit M.turn (M.flip d)∈(orbits M.turn).filter (fun V=>level S V=2) :=
      mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,two⟩
    have hh:=card_pos.mpr ⟨_,mem⟩
    change 0<countLevel M S 2 at hh;omega
  let F:=orbit (face M) x
  have fS:F∈S := (in_darts (coreSub M) x).mp (mem_sdiff.mp hx).1
  have sub:F⊆B:=by
    intro y hy
    obtain ⟨i,rfl⟩:=(mem_filter.mp hy).2.exists_nat_pow_eq
    clear hy
    induction i with
    | zero => simpa using hx
    | succ i ih => rw [pow_succ',Perm.mul_apply];exact closed _ ih
  have iden:F=B:=eq_of_subset_of_card_le sub (by rw [hex F fS,bsize])
  have Bcore:B∈S:=iden ▸ fS
  have fill:inside M=insert B (rimFaces M):=by
    apply face_cover hp (insert B (rimFaces M)) (subset_insert ..)
      (insert_subset (coreSub M Bcore) (fun F rf=>(mem_filter.mp rf).1))
    · intro d hd
      by_cases dbl : M.flip d∈innerDarts M
      · obtain ⟨F,rf,f⟩:=mem_biUnion.mp (mem_filter.mp dbl).1
        exact mem_biUnion.mpr ⟨F,mem_insert_of_mem rf,f⟩
      have edg:({d,M.flip d}:Finset _)∈frontier M := by
        apply (frontier_face hp d hd).mpr
        intro rf
        obtain ⟨_,s,t⟩:=mem_filter.mp hd
        apply dbl
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,rf,own _ _⟩,t,(hp.1 d).1.symm ▸ s⟩
      exact mem_biUnion.mpr ⟨B,mem_insert_self ..,reverse_exposed hp hd edg⟩
    · intro G hg non x hG
      obtain rfl: G=B:=(mem_insert.mp hg).resolve_right non
      obtain ⟨F,rf,f⟩:=mem_biUnion.mp (mem_filter.mp (reverse_inner hp hG)).1
      exact mem_biUnion.mpr ⟨F,mem_insert_of_mem rf,f⟩
  refine ⟨?_,bsize⟩
  change inside M \ rimFaces M={B}
  rw [fill]
  ext G
  have nr:B∉rimFaces M:=(mem_sdiff.mp Bcore).2
  simp only [mem_sdiff,mem_insert,mem_singleton]
  constructor
  · exact fun h=>h.1.resolve_right h.2
  · rintro rfl;exact ⟨Or.inl rfl,nr⟩

theorem fixed_six {n} (hn:0<n) {g:Perm (Fin 3)} (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g)
    (per:(frontier v.1.out.val).card=6) :
    core v.1.out.val={exposed (core v.1.out.val)} ∧ (exposed (core v.1.out.val)).card=6 := by
  classical
  have hp:=v.1.out.property
  obtain ⟨h,cf,ct,ord,ne⟩:=NanoconeMarkedRotation.fixed_class_lift hn rot v
  apply perimeter_six hp _ per
  intro F f
  have insideF:=(coreSub _) f
  apply (hp.2.2.2.2.2.2.2.2.2.1 F insideF).resolve_left
  intro sz
  exact (mem_sdiff.mp f).2 (mem_filter.mpr ⟨insideF,every_pentagon_on_rim hp cf ct (preserves_outside hn hp cf ct) ord ne _ (mem_filter.mpr ⟨insideF,sz⟩)⟩)

end
end NanoconeCore
#print axioms NanoconeCore.perimeter_six
#print axioms NanoconeCore.fixed_six
