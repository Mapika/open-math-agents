import DiskArea
/-! Oriented plane cycle-cut duality on the registered coordinates, using the rank proof of PlanarCut. -/
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconePlanarCut Equiv
open private atOrbit orbit_same orbit_surj face_turn orient edge_card from PlanarCut
variable {K : Type}
private theorem edge_equiv {M : MapData} {w} (hp : IsPatch w M) {f : Fin M.size → K}
    (h : ∀ e : Edge M, f e.val=f (M.flip e.val)) (d) : f d=f (M.flip d) := by
  rcases lt_or_gt_of_ne (hp.1 d).2.symm with lt|gt
  · exact h ⟨d,lt⟩
  · have s : M.flip d < M.flip (M.flip d) := (hp.1 d).1.symm ▸ gt
    simpa [(hp.1 d).1] using (h ⟨M.flip d,s⟩).symm
private theorem reaches {M : MapData} {w} (hp : IsPatch w M) {f : Fin M.size → K}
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
private theorem constant_vertex {M} {w} (hp : IsPatch w M) {f : Vertex M → K}
    (h : ∀ e : Edge M, f (vertex M e.val)=f (vertex M (M.flip e.val))) : ∀ a b, f a=f b := by
  have H := reaches hp (f:=f ∘ vertex M) (fun _ => congrArg f (orbit_same _ Perm.SameCycle.rfl.apply_right)) (edge_equiv hp h)
  rintro a b
  obtain ⟨i,rfl⟩ := orbit_surj M.turn a
  obtain ⟨j,rfl⟩ := orbit_surj M.turn b
  exact H i j
private theorem constant_face {M} {w} (hp : IsPatch w M) {f : Face M → K}
    (h : ∀ e : Edge M, f (incidentFace M e.val)=f (incidentFace M (M.flip e.val))) : ∀ a b, f a=f b := by
  have e := edge_equiv hp (f:=f ∘ incidentFace M) h
  have H := reaches hp (f:=f ∘ incidentFace M) (fun d => (e d).trans (congrArg f (face_turn hp d).symm)) e
  rintro a b
  obtain ⟨i,rfl⟩ := orbit_surj (face M) a
  obtain ⟨j,rfl⟩ := orbit_surj (face M) b
  exact H i j

variable [Field K]

def grad (K : Type) [Field K] {A E : Type} (u v : E → A) : (A → K) →ₗ[K] (E → K) where
  toFun f e := f (u e) - f (v e)
  map_add' f g := by ext e; simp; ring
  map_smul' c f := by ext e; simp [mul_sub]
private theorem grad_rank {A E : Type} [Fintype A] [Fintype E] (o : A) (u v : E → A)
    (con : ∀f : A → K, (∀ e,f (u e)=f (v e)) → ∀a b,f a=f b) :
    Module.finrank K (LinearMap.range (grad K u v)) + 1 = Fintype.card A := by
  let e : LinearMap.ker (grad K u v) ≃ₗ[K] K :=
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
  have h := (grad K u v).finrank_range_add_finrank_ker
  rw [e.finrank_eq] at h
  simpa using h

private theorem paired_sum {M : MapData} {w} (hp : IsPatch w M) (g : Fin M.size → K) :
    (∑ e : Edge M, (g e.val + g (M.flip e.val)))=∑ d, g d := by
  rw [← (orient hp).sum_comp g, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

abbrev vgrad (K : Type) [Field K] (M : MapData) := grad K (fun e : Edge M => vertex M e.val) (fun e => vertex M (M.flip e.val))
abbrev fgrad (K : Type) [Field K] (M : MapData) := grad K (fun e : Edge M => incidentFace M e.val) (fun e => incidentFace M (M.flip e.val))
private theorem stokes {M : MapData} {w} (hp : IsPatch w M) (v : Vertex M → K) (f : Face M → K) :
    (∑ e : Edge M,(vgrad K M v e)*(fgrad K M f e))=0 := by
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
abbrev dot (K : Type) [Field K] (E : Type) [Fintype E] : LinearMap.BilinForm K (E → K) :=
  dotProductBilin K K
theorem dot_nondegenerate (E : Type) [Fintype E] : (dot K E).Nondegenerate := by
  classical
  constructor
  · intro x hx; funext e
    simpa [dot,dotProductBilin,dotProduct_single] using hx (Pi.single e 1)
  · intro x hx; funext e
    simpa [dot,dotProductBilin,single_dotProduct] using hx (Pi.single e 1)

/-- On the literal connected sphere map, every edge flow over a field with balanced
incidence at all vertices is the difference of face potentials. -/
theorem face_coloring {M : MapData} {w} (hp : IsPatch w M) (c : Edge M → K)
    (even : ∀ v : Vertex M → K, ∑ e : Edge M, vgrad K M v e * c e = 0) :
    ∃ f : Face M → K, ∀ e, c e=f (incidentFace M e.val)-f (incidentFace M (M.flip e.val)) := by
  classical
  let B := dot K (Edge M)
  let V : Submodule K _ := LinearMap.range (vgrad K M)
  let F : Submodule K _ := LinearMap.range (fgrad K M)
  have sub : F ≤ B.orthogonal V := by
    rintro _ ⟨f,rfl⟩ _ ⟨v,rfl⟩
    exact stokes hp v f
  have vv := grad_rank (K:=K) (vertex M M.root) _ _ (fun f => constant_vertex hp (f:=f))
  have ff := grad_rank (K:=K) (incidentFace M M.root) _ _ (fun f => constant_face hp (f:=f))
  change Module.finrank K V + 1 = Fintype.card (Vertex M) at vv
  change Module.finrank K F + 1 = Fintype.card (Face M) at ff
  simp only [Vertex,Face,Fintype.card_coe] at vv ff
  have eur := hp.2.2.2.2.2.2.1
  have eqn : F=B.orthogonal V := by
    apply Submodule.eq_of_le_of_finrank_le sub
    rw [LinearMap.BilinForm.finrank_orthogonal (dot_nondegenerate (K:=K) _) V,Module.finrank_pi,edge_card hp]
    omega
  have hc : c∈B.orthogonal V := by rintro _ ⟨v,rfl⟩;exact even v
  rw [←eqn] at hc
  obtain ⟨f,hf⟩ := hc
  exact ⟨f,fun e => (congrFun hf e).symm⟩
end NanoconeFlow
#print axioms NanoconeFlow.face_coloring
