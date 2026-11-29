import CoreSix
namespace NanoconeParity
open OMA.S_oeis_a197988 NanoconePlanarCut Finset Equiv
open private grad dot dot_nondegenerate grad_rank constant_vertex constant_face edge_card stokes paired_sum edge_equiv from PlanarCut

noncomputable section

private theorem neg_bit : ∀ z:Bit, -z=z := by decide

private theorem pair_sum {M w} (hp:IsPatch w M) (D:Finset (Fin M.size))
    (sym:∀ d, d∈D ↔ M.flip d∈D) (f:Face M→Bit) :
    (∑e:Edge M, fgrad M f e*(if e.val∈D then 1 else 0)) =
      ∑A:Face M, (↑(A.val∩D).card:Bit)*f A := by
    classical
    let mark (d:Fin M.size) : Bit := if d∈D then 1 else 0
    have markflip (d) : mark (M.flip d)=mark d := by simp only [mark,←sym d]
    let g (d) := f (incidentFace M d) * mark d
    calc
      _ = ∑e:Edge M,(g e.val+g (M.flip e.val)) := by
        apply sum_congr rfl; intro e _
        change (f (incidentFace M e.val)-f (incidentFace M (M.flip e.val)))*mark e.val = _
        rw [sub_eq_add_neg, neg_bit,add_mul]
        simp [g,markflip]
      _ = ∑d,g d := paired_sum hp g
      _ = ∑ A:Face M, ∑d∈univ.filter (fun d=>incidentFace M d=A),g d := by
        symm; exact Finset.sum_fiberwise _ _ _
      _ = _ := Finset.sum_congr rfl (fun A _=>by
        have fiber : univ.filter (fun d=>incidentFace M d=A)=A.val := by
          ext d
          simp only [mem_filter,mem_univ,true_and]
          constructor
          · intro H; exact (congrArg Subtype.val H) ▸ NanoconeInnerShell.own (face M) d
          · intro H; exact Subtype.ext (NanoconeEar.face_of_mem A.property H)
        rw [fiber]
        calc
          _ = ∑d∈A.val,if d∈D then f A else 0 := by
            apply Finset.sum_congr rfl; intro d hd
            have H : incidentFace M d=A:=Subtype.ext (NanoconeEar.face_of_mem A.property hd)
            by_cases he:d∈D <;> simp [g,H,mark,he]
          _ = _ := by
            rw [← Finset.sum_filter]; simp only [Finset.sum_const,nsmul_eq_mul]
            have hset: A.val.filter (fun d=>d∈D)=A.val∩D:=by ext; simp
            rw [hset])
/-- On a registered sphere patch an unoriented binary edge marking is a vertex
difference if every physical face contains evenly many marked darts. -/
theorem vertex_labels {M w} (hp:IsPatch w M) (D : Finset (Fin M.size))
    (sym : ∀ d, d∈D ↔ M.flip d∈D)
    (even : ∀ F∈orbits (face M), 2 ∣ (F∩D).card) :
    ∃ col : Vertex M → Bit, ∀ d,
      col (vertex M d) - col (vertex M (M.flip d)) = if d∈D then 1 else 0 := by
  classical
  let mark (d:Fin M.size) : Bit := if d∈D then 1 else 0
  let B:=dot (Edge M)
  let V:=LinearMap.range (vgrad M)
  let F:=LinearMap.range (fgrad M)
  have sub: V≤ B.orthogonal F := by
    rintro _ ⟨v,rfl⟩ _ ⟨f,rfl⟩
    change (∑e, fgrad M f e * vgrad M v e)=0
    simpa only [mul_comm] using stokes hp v f
  have vv:=grad_rank (vertex M M.root) _ _ (fun f=>constant_vertex hp (f:=f))
  have ff:=grad_rank (incidentFace M M.root) _ _ (fun f=>constant_face hp (f:=f))
  change Module.finrank Bit V+1=Fintype.card (Vertex M) at vv
  change Module.finrank Bit F+1=Fintype.card (Face M) at ff
  simp only [Vertex,Face,Fintype.card_coe] at vv ff
  have eu:=hp.2.2.2.2.2.2.1
  have eqn : V=B.orthogonal F := by
    apply Submodule.eq_of_le_of_finrank_le sub
    rw [LinearMap.BilinForm.finrank_orthogonal (dot_nondegenerate _) F, Module.finrank_pi,edge_card hp]
    omega
  have markflip (d) : mark (M.flip d)=mark d := by simp only [mark,←sym d]
  have hc : (fun e:Edge M=>mark e.val)∈B.orthogonal F := by
    rintro _ ⟨f,rfl⟩
    change (∑e:Edge M,fgrad M f e*mark e.val)=0
    change (∑e:Edge M, fgrad M f e*(if e.val∈D then 1 else 0))=0
    rw [pair_sum hp D sym]
    apply Finset.sum_eq_zero
    intro A _
    have c : (↑(A.val∩D).card :Bit)=0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (even A.val A.property)
    rw [c,zero_mul]
  rw [←eqn] at hc
  obtain ⟨col,H⟩:=hc
  refine ⟨col,fun d=>?_⟩
  rcases lt_or_gt_of_ne (hp.1 d).2.symm with lt|gt
  · exact congrFun H (⟨d,lt⟩:Edge M)
  · have T:=congrFun H (⟨M.flip d,(hp.1 d).1.symm ▸ gt⟩:Edge M)
    change col (vertex M (M.flip d)) - col (vertex M (M.flip (M.flip d))) = mark (M.flip d) at T
    rw [(hp.1 d).1,markflip] at T
    change _ - _ = mark d
    simpa only [sub_eq_add_neg,neg_bit,add_comm] using T
theorem face_even {M w} (hp:IsPatch w M) (D:Finset (Fin M.size))
    (sym:∀ d, d∈D ↔ M.flip d∈D) (col:Vertex M→Bit)
    (h:∀ d, col (vertex M d)-col (vertex M (M.flip d)) = if d∈D then 1 else 0)
    (F) (hf:F∈orbits (face M)) : 2 ∣ (F∩D).card := by
  classical
  let A:Face M:=⟨F,hf⟩
  let f (a:Face M) : Bit := if a=A then 1 else 0
  have z:=stokes hp col f
  have mark (e:Edge M) : vgrad M col e=(if e.val∈D then 1 else 0) := h e.val
  simp_rw [mark] at z
  have T:=pair_sum hp D sym f
  have H : (∑a:Face M,(↑(a.val∩D).card:Bit)*f a)=0 := by
    rw [←T];simpa only [mul_comm] using z
  have C : (↑(F∩D).card:Bit)=0 := by simpa [f,mul_ite,A] using H
  exact (ZMod.natCast_eq_zero_iff _ _).mp C

theorem unique_color {M w} (hp:IsPatch w M) (c:Edge M→Bit)
    (u v:Vertex M→Bit) (hu:vgrad M u=c) (hv:vgrad M v=c)
    (root:u (vertex M M.root)=v (vertex M M.root)) : u=v := by
  have quiet (e:Edge M) : (u-v) (vertex M e.val)=(u-v) (vertex M (M.flip e.val)) := by
    have H:=congrFun (hu.trans hv.symm) e
    change u (vertex M e.val)-u (vertex M (M.flip e.val)) =
      v (vertex M e.val)-v (vertex M (M.flip e.val)) at H
    change u (vertex M e.val) - v (vertex M e.val) = u (vertex M (M.flip e.val)) - v (vertex M (M.flip e.val))
    linear_combination H
  funext i
  have H:=constant_vertex hp quiet i (vertex M M.root)
  change u i-v i= _-_ at H
  exact sub_eq_zero.mp (H.trans (sub_eq_zero.mpr root))


end
end NanoconeParity
#print axioms NanoconeParity.vertex_labels

#print axioms NanoconeParity.face_even
#print axioms NanoconeParity.unique_color
