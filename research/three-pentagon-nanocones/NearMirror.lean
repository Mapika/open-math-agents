import NanoconeOrbits
/-! STATUS: PARTIAL. Actual reversing involutions in the two marked flanks of
Van Cleemput's near-symmetric boundary. The proof uses the odd exterior cycle
and the familiar free action of positive automorphisms on map darts. The common
dart lemmas are adapted from the signed equal-side rotation formalization. -/
namespace NearMirror
open OMA.S_oeis_a198014 ConeCount ConeCount.NearSymmetric Equiv MulAction
open scoped Pointwise
noncomputable section
variable {w : List ℕ} {M : MapData} {h : Perm (Fin M.size)}

private theorem at_comm {α : Type*} {h f : Perm α} (c : Commute h f) (d : α) :
    h (f d) = f (h d) := DFunLike.congr_fun c.eq d

theorem dart_faithful (hp : IsPatch w M) (cf : Commute h M.flip) (ct : Commute h M.turn)
    {d : Fin M.size} (hd : h d = d) : h = 1 := by
  apply Equiv.ext
  intro e
  change h e = e
  obtain ⟨_,_,_,paths,_⟩ := hp
  induction paths d e with
  | refl => exact hd
  | tail _ adj ih =>
    rcases adj with ⟨t, rfl⟩ | rfl
    · rw [at_comm (ct.zpow_right t), ih]
    · rw [at_comm cf, ih]

private theorem orbit_image {α : Type*} [Fintype α] [DecidableEq α] {f h : Perm α}
    (hc : Commute h f) (d : α) [DecidableRel f.SameCycle] :
    (Finset.univ.filter (f.SameCycle d)).image h = Finset.univ.filter (f.SameCycle (h d)) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, (at_comm (hc.zpow_right t) d).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨(f^t) d, ⟨t,rfl⟩, at_comm (hc.zpow_right t) d⟩

private theorem isCycleOn_orbit {k} (p : Perm (Fin k)) (x) :
    p.IsCycleOn (OMA.S_oeis_a198014.orbit p x) := by
  have mem (u) : u ∈ OMA.S_oeis_a198014.orbit p x ↔ p.SameCycle x u := by simp [OMA.S_oeis_a198014.orbit]
  refine ⟨⟨fun u hu => (mem _).2 <| (mem _).1 hu |>.apply_right,
    p.injective.injOn,?_⟩, fun a ha b hb => ((mem _).1 ha).symm.trans ((mem _).1 hb)⟩
  intro y hy
  exact ⟨p.symm y,(mem _).2 <| ((mem _).1 hy).symm_apply_right,p.apply_symm_apply y⟩

private theorem side_length (n : ℕ) : (side n).length = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [side,List.replicate_succ,Nat.mul_succ] at ih ⊢
    omega

theorem outside_length {n} (hp : IsPatch (boundary n) M) :
    (outside M).card = 6*n+7 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,d,_,hd⟩ := hp
  rcases hd with e|e <;>
    have := congrArg List.length e <;>
    simp [boundaryWord, boundary,side_length] at this <;> omega

private theorem image_face {F} (hf : F ∈ orbits (face M)) (hc : Commute h (face M)) :
    F.image h ∈ orbits (face M) := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hf
  exact Finset.mem_image.mpr ⟨h x,Finset.mem_univ _,(orbit_image hc x).symm⟩

theorem preserves_outside {n} (_hn : 0<n) (hp : IsPatch (boundary n) M)
    (cf : Commute h M.flip) (ct : Commute h M.turn) : (outside M).image h = outside M := by
  classical
  by_contra ne
  have hf : outside M ∈ orbits (face M) := Finset.mem_image.mpr ⟨M.root,Finset.mem_univ _,rfl⟩
  have img := image_face hf (ct.mul_right cf)
  have ins : (outside M).image h ∈ inside M := Finset.mem_erase.mpr ⟨ne,img⟩
  have sizes := hp.2.2.2.2.2.2.2.2.2.1 _ ins
  rw [Finset.card_image_of_injective _ h.injective, outside_length hp] at sizes
  omega

theorem flip_not_outside (hp : IsPatch w M) {d} (hd : d ∈ outside M) : M.flip d ∉ outside M := by
  intro hflip
  have both := ((Finset.mem_filter.mp hd).2).symm.trans (Finset.mem_filter.mp hflip).2
  have returns : face M (M.flip d) = M.turn d := by simp [face,Perm.mul_apply,(hp.1 d).1]
  have inFace : (face M).SameCycle d (M.turn d) := returns ▸ both.apply_right
  have fixed := hp.2.2.2.2.2.2.2.1 d (M.turn d) inFace Perm.SameCycle.rfl.apply_right
  have trivial : OMA.S_oeis_a198014.orbit M.turn d = {d} := by
    ext e
    simp only [OMA.S_oeis_a198014.orbit,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun H => (H.eq_of_left fixed.symm).symm,fun H => H.symm.sameCycle M.turn⟩
  have deg := hp.2.2.2.2.2.2.2.2.1 d
  simp [degree,trivial] at deg

private theorem anchor_exists (n : ℕ) (c : Classes (boundary n)) :
    ∃ d ∈ outside c.out.val, boundaryWord c.out.val d=boundary n ∨
      boundaryWord c.out.val d=(boundary n).reverse := c.out.property.2.2.2.2.2.2.2.2.2.2.2.2

private def anchor (n : ℕ) (c : Classes (boundary n)) := Classical.choose (anchor_exists n c)
private theorem on_rim (n : ℕ) (c : Classes (boundary n)) : anchor n c ∈ outside c.out.val :=
  (Classical.choose_spec (anchor_exists n c)).1

private def pos (n : ℕ) (c : Classes (boundary n)) (i : Fin 2) : ℕ := by
  classical
  exact if boundaryWord c.out.val (anchor n c)=boundary n then (2*n+1)*i.val
    else (boundary n).length-2-(2*n+1)*i.val
private def z (n : ℕ) (c : Classes (boundary n)) (i : Fin 2) :=
  (face c.out.val ^ pos n c i) (anchor n c)
private theorem corners_eq (n : ℕ) (c : Classes (boundary n)) (i : Fin 2) :
    corners n c i = {z n c i, c.out.val.flip (z n c i)} := rfl

private theorem outside_z (n : ℕ) (c : Classes (boundary n)) (i) : z n c i ∈ outside c.out.val :=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (on_rim n c)).2.pow_right⟩

private theorem exterior_dart (n) (c : Classes (boundary n)) {i u} (hu : u∈outside c.out.val)
    (edge : u ∈ corners n c i) : u=z n c i := by
  rw [corners_eq] at edge
  exact edge.resolve_right fun bad => flip_not_outside c.out.property (outside_z n c i) (bad ▸ hu)

private theorem boundary_length (n) (c : Classes (boundary n)) :
    (boundary n).length = 6*n+7 := by
  rcases (Classical.choose_spec (anchor_exists n c)).2 with H|H <;>
    have L := congrArg List.length H <;> simp [boundaryWord,outside_length c.out.property] at L <;> omega

private theorem pos_bounds {n} (hn : 0<n) (c : Classes (boundary n)) (i) :
    pos n c i < (outside c.out.val).card := by
  rw [outside_length c.out.property]
  unfold pos
  rw [boundary_length n c]
  split <;> fin_cases i <;> simp <;> omega

private theorem pos_injective {n} (hn : 0<n) (c : Classes (boundary n)) :
    Function.Injective (pos n c) := by
  intro i j eqn
  unfold pos at eqn
  rw [boundary_length n c] at eqn
  split at eqn <;> fin_cases i <;> fin_cases j <;> simp_all <;> omega

private theorem corners_inj {n} (hn : 0<n) (c : Classes (boundary n)) :
    Function.Injective (corners n c) := by
  intro i j eqn
  have eqz : z n c i = z n c j := exterior_dart n c (outside_z n c i)
    (eqn ▸ (by rw [corners_eq]; exact Set.mem_insert _ _))
  have H := (isCycleOn_exterior c).pow_apply_eq_pow_apply (on_rim n c) |>.1 eqz
  exact pos_injective hn c (H.eq_of_lt_of_lt (pos_bounds hn c i) (pos_bounds hn c j))
where
  isCycleOn_exterior (c : Classes (boundary n)) : (face c.out.val).IsCycleOn (outside c.out.val) := by
    let p := face c.out.val
    let d := c.out.val.root
    have mem u : u ∈ outside c.out.val ↔ p.SameCycle d u := by simp [outside,OMA.S_oeis_a198014.orbit,p,d]
    refine ⟨⟨fun _ hu => (mem _).2 ((mem _).1 hu).apply_right,p.injective.injOn,?_⟩,
      fun _ ha _ hb => ((mem _).1 ha).symm.trans ((mem _).1 hb)⟩
    intro y hy
    exact ⟨p.symm y,(mem _).2 ((mem _).1 hy).symm_apply_right,p.apply_symm_apply y⟩

private theorem square_positive {α : Type*} {f t h : Perm α} {b : Set α}
    (hh : h ∈ mapGroup f t b) : Commute (h^2) f ∧ Commute (h^2) t := by
  have cf : Commute h f := by
    have := (Subgroup.mem_centralizer_singleton_iff.mp hh.1.1)
    exact this
  have hs := hh.1.2
  change ConjAct.toConjAct h ∈ stabilizer (ConjAct (Perm α)) ({t,t⁻¹} : Set (Perm α)) at hs
  have H := (mem_stabilizer_iff.mp hs)
  have mem : (ConjAct.toConjAct h) • t ∈ ({t,t⁻¹} : Set _) := H ▸ Set.smul_mem_smul_set (Set.mem_insert _ _)
  change h*t*h⁻¹=t ∨ h*t*h⁻¹=t⁻¹ at mem
  refine ⟨cf.pow_left 2,?_⟩
  rcases mem with e|e
  · exact (show Commute h t from mul_inv_eq_iff_eq_mul.mp e).pow_left 2
  · have e' : h*t⁻¹*h⁻¹=t := by simpa [mul_assoc] using congrArg Inv.inv e
    change h^2*t=t*h^2
    have e1 := mul_inv_eq_iff_eq_mul.mp e
    have e2 := mul_inv_eq_iff_eq_mul.mp e'
    calc h^2*t = h*(h*t) := by simp [pow_two,mul_assoc]
         _ = h*(t⁻¹*h) := by rw [e1]
         _ = (h*t⁻¹)*h := by simp [mul_assoc]
         _ = (t*h)*h := by rw [e2]
         _ = t*h^2 := by simp [pow_two,mul_assoc]

private abbrev swapFlanks := Equiv.swap (0 : Fin 2) 1

/-- A positive involution acts trivially on this connected map. Its restriction
to the odd exterior cycle would have to be a rotation of order dividing two. -/
theorem positive_involution_trivial {n : ℕ} (hn : 0<n) (hp : IsPatch (boundary n) M)
    (cf : Commute h M.flip) (ct : Commute h M.turn) (sq : h^2=1) : h=1 := by
  let d := M.root
  let p := face M
  have hd : d ∈ outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Perm.SameCycle.rfl⟩
  have out := preserves_outside hn hp cf ct
  have hhu : h d ∈ outside M := out ▸ Finset.mem_image_of_mem _ hd
  obtain ⟨j,shift⟩ := (Finset.mem_filter.mp hhu).2.exists_nat_pow_eq
  change (p^j) d = h d at shift
  have cc : Commute h p := ct.mul_right cf
  have eqn : (p^(2*j)) d=d := by
    rw [show 2*j=j+j by omega,pow_add,Perm.mul_apply,shift,←at_comm (cc.pow_right j),shift]
    exact DFunLike.congr_fun sq d
  have cyc := isCycleOn_orbit p d
  have div := (cyc.pow_apply_eq hd).1 eqn
  change (outside M).card ∣ 2*j at div
  rw [outside_length hp] at div
  have cop : Nat.Coprime (6*n+7) 2 := by
    rw [Nat.coprime_comm,Nat.coprime_two_left]
    exact ⟨3*n+3,by omega⟩
  have dj := cop.dvd_of_dvd_mul_left div
  apply dart_faithful hp cf ct
  rw [←shift]
  apply (cyc.pow_apply_eq hd).2
  change (outside M).card ∣ j
  rwa [outside_length hp]

private theorem lift_characterization {n} (hn : 0<n) (c : Classes (boundary n))
    (hs : swapFlanks ∈ symmetry n c) :
    ∃ h : Perm (Fin c.out.val.size), h ∈ mapGroup c.out.val.flip c.out.val.turn
      {z | z ∈ outside c.out.val ∨ c.out.val.flip z ∈ outside c.out.val} ∧ Commute h c.out.val.flip ∧
      h*c.out.val.turn*h⁻¹=c.out.val.turn⁻¹ ∧ h^2=1 ∧ h≠1 ∧
      ∀ i, h • corners n c i = corners n c (swapFlanks i) := by
  obtain ⟨h,hh,edge⟩ := hs
  obtain ⟨cf2,ct2⟩ := square_positive hh
  have ef : h^2 • corners n c 0 = corners n c 0 := by
    rw [pow_two,mul_smul,edge,edge]
    rfl
  have out := preserves_outside hn c.out.property cf2 ct2
  have e0 : (h^2) (z n c 0) ∈ corners n c 0 := ef ▸
    Set.smul_mem_smul_set (show z n c 0 ∈ corners n c 0 from by rw [corners_eq]; exact Set.mem_insert _ _)
  have order : h^2=1 := dart_faithful c.out.property cf2 ct2
    (exterior_dart n c (out ▸ Finset.mem_image_of_mem _ (outside_z n c 0)) e0)
  have ne : h≠1 := by
    intro he
    have e : corners n c 0 = corners n c 1 := by simpa [he,swapFlanks] using edge 0
    exact (by decide : (0 : Fin 2) ≠ 1) (corners_inj hn c e)
  have cf : Commute h c.out.val.flip := Subgroup.mem_centralizer_singleton_iff.mp hh.1.1
  have ht := hh.1.2
  change ConjAct.toConjAct h ∈ stabilizer (ConjAct (Perm _))
    ({c.out.val.turn,c.out.val.turn⁻¹} : Set (Perm _)) at ht
  have mem : ConjAct.toConjAct h • c.out.val.turn ∈
      ({c.out.val.turn,c.out.val.turn⁻¹} : Set _) :=
    (mem_stabilizer_iff.mp ht) ▸ Set.smul_mem_smul_set (Set.mem_insert _ _)
  change h*c.out.val.turn*h⁻¹=c.out.val.turn ∨ h*c.out.val.turn*h⁻¹=c.out.val.turn⁻¹ at mem
  refine ⟨h,hh,cf,mem.resolve_left (fun eqn => ?_),order,ne,edge⟩
  exact ne (positive_involution_trivial hn c.out.property cf (mul_inv_eq_iff_eq_mul.mp eqn) order)

private theorem fixed_mem {n} (v : fixed n swapFlanks) : swapFlanks ∈ symmetry n v.1 := by
  obtain ⟨c,⟨q,hq⟩⟩ := v
  induction q using Quotient.inductionOn with
  | _ a =>
    change ((swapFlanks*a : Perm (Fin 2)) : _ ⧸ symmetry n c) = a at hq
    have mem := QuotientGroup.eq.mp hq.symm
    have eqn : ∀ b : Perm (Fin 2), b⁻¹*(swapFlanks*b)=swapFlanks := by decide
    rwa [eqn] at mem

/-- Every marking fixed by the nonidentity flank exchange has a genuine
reflection acting on all darts of its underlying registered map. -/
theorem fixed_reflection {n} (hn : 0<n) (v : fixed n (Equiv.swap (0:Fin 2) 1)) :
    ∃ h : Perm (Fin v.1.out.val.size), Commute h v.1.out.val.flip ∧
      h*v.1.out.val.turn*h⁻¹=v.1.out.val.turn⁻¹ ∧ h^2=1 ∧ h≠1 ∧
      ∀ i, h • corners n v.1 i = corners n v.1 (Equiv.swap (0:Fin 2) 1 i) := by
  obtain ⟨h,_,rest⟩ := lift_characterization hn v.1 (fixed_mem v)
  exact ⟨h,rest⟩

/-- A mirror is an automorphism of the actual rimmed map reversing its turn
and exchanging the unordered flanking edges. -/
def IsFlankMirror {n} (c : Classes (boundary n)) (h : Perm (Fin c.out.val.size)) : Prop :=
  h ∈ mapGroup c.out.val.flip c.out.val.turn
    {z | z ∈ outside c.out.val ∨ c.out.val.flip z ∈ outside c.out.val} ∧
  h*c.out.val.turn*h⁻¹=c.out.val.turn⁻¹ ∧
  ∀ i, h • corners n c i = corners n c (swapFlanks i)

private theorem positive_edge_rigid {n} (hn : 0<n) (c : Classes (boundary n))
    (h : Perm (Fin c.out.val.size)) (cf : Commute h c.out.val.flip)
    (ct : Commute h c.out.val.turn) (edge : h • corners n c 0 = corners n c 0) : h=1 := by
  apply dart_faithful c.out.property cf ct
  apply exterior_dart n c
  · exact preserves_outside hn c.out.property cf ct ▸ Finset.mem_image_of_mem _ (outside_z n c 0)
  · exact edge ▸ Set.smul_mem_smul_set
      (show z n c 0 ∈ corners n c 0 from by rw [corners_eq]; exact Set.mem_insert _ _)

theorem mirror_unique {n} (hn : 0<n) (c : Classes (boundary n))
    {h k : Perm (Fin c.out.val.size)} (hh : IsFlankMirror c h) (hk : IsFlankMirror c k) : h=k := by
  obtain ⟨hm,ht,he⟩ := hh
  obtain ⟨km,kt,ke⟩ := hk
  have a : Commute h c.out.val.flip := Subgroup.mem_centralizer_singleton_iff.mp hm.1.1
  have b : Commute k c.out.val.flip := Subgroup.mem_centralizer_singleton_iff.mp km.1.1
  have ih : h⁻¹*c.out.val.turn⁻¹=c.out.val.turn*h⁻¹ := by rw [←ht]; group
  have ct : Commute (h⁻¹*k) c.out.val.turn := by
    change (h⁻¹*k)*_=_
    rw [mul_assoc,mul_inv_eq_iff_eq_mul.mp kt,←mul_assoc,ih,mul_assoc]
  have edge : (h⁻¹*k) • corners n c 0 = corners n c 0 := by
    rw [mul_smul,ke,←he,inv_smul_smul]
  exact inv_mul_eq_one.mp (positive_edge_rigid hn c _ (a.inv_left.mul_left b) ct edge)

/-- Every physical mirror realizing the flank exchange is a nontrivial involution. -/
theorem mirror_order {n} (hn : 0<n) (c : Classes (boundary n))
    {h : Perm (Fin c.out.val.size)} (hh : IsFlankMirror c h) : h^2=1 ∧ h≠1 := by
  have hs : swapFlanks ∈ symmetry n c := ⟨h,hh.1,hh.2.2⟩
  obtain ⟨k,km,_,rev,ord,ne,edge⟩ := lift_characterization hn c hs
  have eqn := mirror_unique hn c hh (h:=h) (k:=k) ⟨km,rev,edge⟩
  simpa [eqn] using And.intro ord ne

private theorem all_mem {n} {c : Classes (boundary n)} (hs : swapFlanks ∈ symmetry n c) :
    ∀ g, g ∈ symmetry n c := by
  have two : ∀ b : Perm (Fin 2), b=1 ∨ b=swapFlanks := by decide
  intro g
  rcases two g with rfl|rfl
  · exact (symmetry n c).one_mem
  · exact hs

/-- The reflection term counts each unmarked mirror-symmetric class once. -/
noncomputable def markedEquiv {n} (hn : 0<n) :
    fixed n swapFlanks ≃ {c : Classes (boundary n) // ∃ h, IsFlankMirror c h} := by
  classical
  let f (v : fixed n swapFlanks) : {c : Classes (boundary n) // ∃ h, IsFlankMirror c h} := by
    refine ⟨v.1,?_⟩
    obtain ⟨h,hm,_,rev,_,_,edge⟩ := lift_characterization hn v.1 (fixed_mem v)
    exact ⟨h,hm,rev,edge⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨c,⟨x,hx⟩⟩ ⟨d,⟨y,hy⟩⟩ eqn
    have cd : c=d := congrArg Subtype.val eqn
    subst d
    congr 1
    apply Subtype.ext
    have all := all_mem (fixed_mem (n:=n) ⟨c,⟨x,hx⟩⟩)
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b => exact QuotientGroup.eq.mpr (all _)
  · rintro ⟨c,hc⟩
    obtain ⟨h,hm,_,edge⟩ := hc
    have mem : swapFlanks ∈ symmetry n c := ⟨h,hm,edge⟩
    have fixedOne : ((1 : Perm (Fin 2)) : _ ⧸ symmetry n c) ∈ fixedBy _ swapFlanks := by
      change ((swapFlanks*1 : Perm (Fin 2)) : _ ⧸ symmetry n c) = ((1 : Perm (Fin 2)) : _ ⧸ symmetry n c)
      exact QuotientGroup.eq.mpr (all_mem mem _)
    exact ⟨⟨c,⟨(1 : Perm (Fin 2)),fixedOne⟩⟩,rfl⟩

theorem reflected_count {n} (hn : 0<n) :
    Nat.card (fixed n (Equiv.swap (0:Fin 2) 1)) =
      Nat.card {c : Classes (boundary n) // ∃ h, IsFlankMirror c h} :=
  Nat.card_congr (markedEquiv hn)

#print axioms fixed_reflection
#print axioms mirror_unique
#print axioms mirror_order
#print axioms reflected_count
end
end NearMirror
