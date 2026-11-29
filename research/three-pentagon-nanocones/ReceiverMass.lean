import SpokeVertices
namespace NanoconeParity
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCore NanoconeCurvature NanoconeRimStarts NanoconeRimChords NanoconeInnerShell NanoconeRotation NanoconeRimEdges NanoconeSectors Finset Equiv
open private orbit_same from PlanarCut
open private mark_flip from AlignedColor
noncomputable section

theorem receiver_mass {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g)
    (aligned:∀ F∈rimFaces v.1.out.val, F.card=5 ↔ (contacts v.1.out.val F).card=3) :
    let M:=v.1.out.val
    2*(3*(receivers M).card-3*n) ≤ (innerMark M).card := by
  classical
  let M:=v.1.out.val
  have hp:IsPatch (boundary n) M:=v.1.out.property
  obtain ⟨col,law⟩:=(aligned_coloring hn rot v).mp aligned
  let C (d:Fin M.size) := col (vertex M d)
  let R:=receivers M
  let D:=R.biUnion (fun V=>V.val)
  let E:=ends M
  let B:=D\E
  have law' (d) : C d-C (M.flip d) = if d∈innerMark M then 1 else 0:=law d
  have turn (d) : C (M.turn d)=C d:=congrArg col (orbit_same _ Perm.SameCycle.rfl.apply_left)
  have edge {d} (od:outerVertex M d) : C d=C (M.flip d):=by
    apply sub_eq_zero.mp
    rw [law',if_neg (fun x=> (mem_filter.mp x).2.1 od)]
  have outer_color {d} (od:d∈outside M) : C d=C M.root := by
    obtain ⟨i,rfl⟩:=(mem_filter.mp od).2.exists_nat_pow_eq
    clear od
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Perm.mul_apply]
      let x:=(face M^i) M.root
      have ox:x∈outside M:=mem_filter.mpr ⟨mem_univ _,Perm.SameCycle.rfl.pow_right⟩
      exact (turn (M.flip x)).trans ((edge ⟨x,ox,Perm.SameCycle.rfl⟩).symm.trans ih)
  have d_orbit {x} (dx:x∈D) : ∃ e∈E, vertex M x=vertex M e := by
    obtain ⟨V,hV,hx⟩:=mem_biUnion.mp dx
    obtain ⟨e,he,rfl⟩:=mem_image.mp hV
    exact ⟨e,he,orbit_same _ (mem_filter.mp hx).2.symm⟩
  have off {x} (dx:x∈D) : ¬outerVertex M x :=by
    obtain ⟨e,he,eqn⟩:=d_orbit dx
    have xs:x∈(vertex M e).val:=eqn ▸ own M.turn x
    rintro ⟨a,oa,s⟩;exact end_off hn rot v he ⟨a,oa,s.trans (mem_filter.mp xs).2.symm⟩
  have color {x} (dx:x∈D) : C x = C M.root := by
    obtain ⟨e,he,eqn⟩:=d_orbit dx
    obtain ⟨i,ic,rfl⟩:=mem_image.mp he
    have O:outerVertex M (M.turn i):=⟨i,(mem_filter.mp ic).1,Perm.SameCycle.rfl.apply_right⟩
    exact (congrArg col eqn).trans ((edge O).symm.trans ((turn i).trans (outer_color (mem_filter.mp ic).1)))
  have Bsub:B⊆innerMark M :=by
    intro x hx
    obtain ⟨dx,ex⟩:=mem_sdiff.mp hx
    have o:=off dx
    apply mem_filter.mpr;refine ⟨mem_univ _,o,?_⟩
    intro other
    have notR:x∉outside M:=fun h=>o ⟨x,h,Perm.SameCycle.rfl⟩
    have noR:M.flip x∉outside M:=by
      intro h
      have nxt:face M (M.flip x)∈outside M:=mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.apply_right⟩
      have hit:M.turn x∈outside M:=by simpa [face,Perm.mul_apply,(hp.1 _).1] using nxt
      exact o ⟨M.turn x,hit,Perm.SameCycle.rfl.apply_left⟩
    obtain ⟨i,oi,ci,link⟩:=spoke_at_vertex hp other noR (by simpa [(hp.1 _).1] using notR)
    apply ex;apply mem_image.mpr
    exact ⟨i,mem_filter.mpr ⟨oi,ci⟩,(congrArg M.flip link.symm).trans (hp.1 x).1⟩
  have opposite :Disjoint B (B.image M.flip):=by
    apply disjoint_left.mpr
    intro x bx hy;obtain ⟨y,byB,rfl⟩:=mem_image.mp hy
    have q:=law' y
    rw [if_pos (Bsub byB),color (mem_sdiff.mp byB).1,color (mem_sdiff.mp bx).1,sub_self] at q
    exact zero_ne_one q
  have double_bound:2*B.card≤(innerMark M).card:=by
    have sub:B∪B.image M.flip ⊆innerMark M:=by
      apply union_subset Bsub
      rintro x h;obtain ⟨y,hy,rfl⟩:=mem_image.mp h
      exact (mark_flip hp y).mp (Bsub hy)
    have H:=card_le_card sub
    rw [card_union_of_disjoint opposite,card_image_of_injective _ M.flip.injective] at H
    omega
  have ed:E.card=3*n:=by
    change ((cubic M).image (spokeEnd M)).card=_
    have inj:Function.Injective (spokeEnd M):= M.flip.injective.comp M.turn.injective
    rw [card_image_of_injective _ inj,cubic_count hp]
  have dcard:D.card=3*R.card:=by
    have dis:(R:Set (Vertex M)).PairwiseDisjoint (fun V=>V.val):=by
      intro V _ W _ neq
      apply disjoint_left.mpr;intro x hV hW
      obtain ⟨a,_,eqV⟩:=mem_image.mp V.property
      obtain ⟨b,_,eqW⟩:=mem_image.mp W.property
      change x∈V.val at hV; change x∈W.val at hW
      rw [←eqV] at hV;rw [←eqW] at hW
      exact neq (Subtype.ext (eqV.symm.trans ((NanoconeEar.sameOrb M.turn ((mem_filter.mp hV).2.trans (mem_filter.mp hW).2.symm)).trans eqW)))
    have sz (V:Vertex M) (h:V∈R) : V.val.card=3:=by
      obtain ⟨e,he,rfl⟩:=mem_image.mp h
      exact cubic_inside hp (end_off hn rot v he)
    change (R.biUnion _).card=_
    rw [card_biUnion dis,sum_congr rfl (g:=fun _=>3) sz]
    simp [Nat.mul_comm]
  have es:E⊆D:=fun x hx=>mem_biUnion.mpr ⟨vertex M x,mem_image_of_mem _ hx,own _ x⟩
  have bcard:B.card=D.card-E.card:=card_sdiff_of_subset es
  change 2*(3*R.card-3*n)≤(innerMark M).card
  rw [bcard,dcard,ed] at double_bound
  exact double_bound

end
end NanoconeParity
#print axioms NanoconeParity.receiver_mass
