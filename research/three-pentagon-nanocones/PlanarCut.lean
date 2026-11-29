import RimChords
/-! Finite face and vertex incidence on the registered dart model. -/
open OMA.S_oeis_a197988 Equiv
namespace NanoconePlanarCut
abbrev Bit := ZMod 2
abbrev Vertex (M : MapData) := ↥(orbits M.turn)
abbrev Face (M : MapData) := ↥(orbits (face M))
abbrev Edge (M : MapData) := {d : Fin M.size // d < M.flip d}
private def atOrbit {k} (p : Perm (Fin k)) (d : Fin k) : ↥(orbits p) :=
  ⟨orbit p d, Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩⟩
private theorem orbit_same {k} (p : Perm (Fin k)) {d e} (h : p.SameCycle d e) : atOrbit p d=atOrbit p e := by
  apply Subtype.ext
  ext i
  simp only [atOrbit,orbit,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨h.symm.trans,h.trans⟩
private theorem orbit_surj {k} (p : Perm (Fin k)) : Function.Surjective (atOrbit p) := by
  rintro ⟨u,hu⟩
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hu
  exact ⟨d,rfl⟩
def vertex (M : MapData) := atOrbit M.turn
def incidentFace (M : MapData) := atOrbit (face M)
private theorem face_turn {M : MapData} {w} (hp : IsPatch w M) (d) :
    incidentFace M (M.turn d)=incidentFace M (M.flip d) := by
  have eqn : face M (M.flip d)=M.turn d := by simp [face,Perm.mul_apply,(hp.1 _).1]
  rw [←eqn]; exact orbit_same _ Perm.SameCycle.rfl.apply_left
private theorem edge_equiv {M : MapData} {w} (hp : IsPatch w M) {f : Fin M.size → Bit}
    (h : ∀ e : Edge M, f e.val=f (M.flip e.val)) (d) : f d=f (M.flip d) := by
  rcases lt_or_gt_of_ne (hp.1 d).2.symm with lt|gt
  · exact h ⟨d,lt⟩
  · have s : M.flip d < M.flip (M.flip d) := (hp.1 d).1.symm ▸ gt
    simpa [(hp.1 d).1] using (h ⟨M.flip d,s⟩).symm
private theorem reaches {M : MapData} {w} (hp : IsPatch w M) {f : Fin M.size → Bit}
    (turn : ∀ d, f d=f (M.turn d)) (edge : ∀ d, f d=f (M.flip d)) : ∀ a b, f a=f b := by
  intro a b
  induction hp.2.2.2.1 a b with
  | refl => rfl
  | tail _ H ih =>
    apply ih.trans
    rcases H with s|rfl
    · obtain ⟨i,rfl⟩ := s.exists_nat_pow_eq
      clear s
      induction i with
      | zero => simp
      | succ i IH => simpa only [pow_succ',Perm.mul_apply] using IH.trans (turn _)
    · exact edge _
private theorem constant_vertex {M} {w} (hp : IsPatch w M) {f : Vertex M → Bit}
    (h : ∀ e : Edge M, f (vertex M e.val)=f (vertex M (M.flip e.val))) : ∀ a b, f a=f b := by
  have H := reaches hp (f:=f ∘ vertex M) (fun _ => congrArg f (orbit_same _ Perm.SameCycle.rfl.apply_right)) (edge_equiv hp h)
  rintro a b
  obtain ⟨i,rfl⟩ := orbit_surj M.turn a
  obtain ⟨j,rfl⟩ := orbit_surj M.turn b
  exact H i j
private theorem constant_face {M} {w} (hp : IsPatch w M) {f : Face M → Bit}
    (h : ∀ e : Edge M, f (incidentFace M e.val)=f (incidentFace M (M.flip e.val))) : ∀ a b, f a=f b := by
  have e := edge_equiv hp (f:=f ∘ incidentFace M) h
  have H := reaches hp (f:=f ∘ incidentFace M) (fun d => (e d).trans (congrArg f (face_turn hp d).symm)) e
  rintro a b
  obtain ⟨i,rfl⟩ := orbit_surj (face M) a
  obtain ⟨j,rfl⟩ := orbit_surj (face M) b
  exact H i j

private def grad {A E : Type} (u v : E → A) : (A → Bit) →ₗ[Bit] (E → Bit) where
  toFun f e := f (u e) - f (v e)
  map_add' f g := by ext e; simp; ring
  map_smul' c f := by ext e; simp [mul_sub]
private theorem grad_rank {A E : Type} [Fintype A] [Fintype E] (o : A) (u v : E → A)
    (con : ∀f : A → Bit, (∀ e,f (u e)=f (v e)) → ∀a b,f a=f b) :
    Module.finrank Bit (LinearMap.range (grad u v)) + 1 = Fintype.card A := by
  let e : LinearMap.ker (grad u v) ≃ₗ[Bit] Bit :=
    { toFun := fun f => f.val o
      invFun := fun z => ⟨fun _ => z, by ext e; exact sub_self z⟩
      left_inv := by
        rintro ⟨f,hf⟩
        apply Subtype.ext
        funext i
        exact con f (fun e => sub_eq_zero.mp (congrFun hf e)) o i
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := (grad u v).finrank_range_add_finrank_ker
  rw [e.finrank_eq] at h
  simpa using h

private def orient {M : MapData} {w} (hp : IsPatch w M) : (Edge M ⊕ Edge M) ≃ Fin M.size :=
    { toFun := Sum.elim Subtype.val (fun u => M.flip u.val)
      invFun := fun d => if h:d<M.flip d then Sum.inl ⟨d,h⟩ else Sum.inr ⟨M.flip d,by have := (hp.1 d).2; rw [(hp.1 d).1]; omega⟩
      left_inv := by
        rintro (⟨d,hd⟩|⟨d,hd⟩)
        · simp [hd]
        · simp [(hp.1 d).1,hd.not_gt]
      right_inv := by intro d; by_cases h : d < M.flip d <;> simp [h,(hp.1 _).1] }
private theorem edge_card {M : MapData} {w} (hp : IsPatch w M) : Fintype.card (Edge M)=M.size/2 := by
  have h := Fintype.card_congr (orient hp)
  simp only [Fintype.card_sum,Fintype.card_fin] at h
  omega
private theorem paired_sum {M : MapData} {w} (hp : IsPatch w M) (g : Fin M.size → Bit) :
    (∑ e : Edge M, (g e.val + g (M.flip e.val)))=∑ d, g d := by
  rw [← (orient hp).sum_comp g, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

abbrev vgrad (M : MapData) := grad (fun e : Edge M => vertex M e.val) (fun e => vertex M (M.flip e.val))
abbrev fgrad (M : MapData) := grad (fun e : Edge M => incidentFace M e.val) (fun e => incidentFace M (M.flip e.val))
private theorem stokes {M : MapData} {w} (hp : IsPatch w M) (v : Vertex M → Bit) (f : Face M → Bit) :
    (∑ e : Edge M,(vgrad M v e)*(fgrad M f e))=0 := by
  let g (d : Fin M.size) := (v (vertex M d)-v (vertex M (M.flip d)))*f (incidentFace M d)
  calc
    _ = ∑ e : Edge M, (g e.val + g (M.flip e.val)) := by
      apply Finset.sum_congr rfl; intro e _
      simp only [vgrad,fgrad,grad,LinearMap.coe_mk,AddHom.coe_mk,g,(hp.1 e.val).1]; ring
    _ = ∑ d, g d := paired_sum hp g
    _ = 0 := by
      have h1 d : vertex M (face M d)=vertex M (M.flip d) := orbit_same _ Perm.SameCycle.rfl.apply_left
      have h2 d : incidentFace M (face M d)=incidentFace M d := orbit_same _ Perm.SameCycle.rfl.apply_left
      have H := Equiv.sum_comp (face M) (fun d => v (vertex M d)*f (incidentFace M d))
      simp only [h1,h2] at H
      simpa [g,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr H.symm
private abbrev dot (E : Type) [Fintype E] : LinearMap.BilinForm Bit (E → Bit) :=
  dotProductBilin Bit Bit
private theorem dot_nondegenerate (E : Type) [Fintype E] : (dot E).Nondegenerate := by
  classical
  constructor
  · intro x hx; funext e
    simpa [dot,dotProductBilin,dotProduct_single] using hx (Pi.single e 1)
  · intro x hx; funext e
    simpa [dot,dotProductBilin,single_dotProduct] using hx (Pi.single e 1)

/-- On the literal connected sphere map, every binary edge set with even
incidence at all vertices is the interface of a face coloring. -/
theorem face_coloring {M : MapData} {w} (hp : IsPatch w M) (c : Edge M → Bit)
    (even : ∀ v : Vertex M → Bit, ∑ e : Edge M, vgrad M v e * c e = 0) :
    ∃ f : Face M → Bit, ∀ e, c e=f (incidentFace M e.val)-f (incidentFace M (M.flip e.val)) := by
  classical
  let B := dot (Edge M)
  let V := LinearMap.range (vgrad M)
  let F := LinearMap.range (fgrad M)
  have sub : F ≤ B.orthogonal V := by
    rintro _ ⟨f,rfl⟩ _ ⟨v,rfl⟩
    exact stokes hp v f
  have vv := grad_rank (vertex M M.root) _ _ (fun f => constant_vertex hp (f:=f))
  have ff := grad_rank (incidentFace M M.root) _ _ (fun f => constant_face hp (f:=f))
  change Module.finrank Bit V + 1 = Fintype.card (Vertex M) at vv
  change Module.finrank Bit F + 1 = Fintype.card (Face M) at ff
  simp only [Vertex,Face,Fintype.card_coe] at vv ff
  have eur := hp.2.2.2.2.2.2.1
  have eqn : F=B.orthogonal V := by
    apply Submodule.eq_of_le_of_finrank_le sub
    rw [LinearMap.BilinForm.finrank_orthogonal (dot_nondegenerate _) V,Module.finrank_pi,edge_card hp]
    omega
  have hc : c∈B.orthogonal V := by rintro _ ⟨v,rfl⟩;exact even v
  rw [←eqn] at hc
  obtain ⟨f,hf⟩ := hc
  exact ⟨f,fun e => (congrFun hf e).symm⟩
end NanoconePlanarCut
#print axioms NanoconePlanarCut.face_coloring
