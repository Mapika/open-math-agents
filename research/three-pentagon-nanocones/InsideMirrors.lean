import NearAxis

/-! STATUS: PARTIAL. The action of a near-symmetric flank mirror on the three
actual interior pentagonal faces of a registered three-pentagon nanocone. -/
namespace InsideMirrors
open OMA.S_oeis_a198014 Equiv
open scoped Pointwise
noncomputable section

private theorem action_laws {n : ℕ} (hn : 0<n) (c : Classes (boundary n))
    (h : Perm (Fin c.out.val.size)) (hm : NearMirror.IsFlankMirror c h) :
    let M := c.out.val
    let q := M.flip*h
    q^2=1 ∧ q*face M*q⁻¹=(face M)⁻¹ ∧ (outside M).image q=outside M := by
  classical
  let M := c.out.val
  let q := M.flip*h
  change q^2=1 ∧ q*face M*q⁻¹=(face M)⁻¹ ∧ (outside M).image q=outside M
  have hp := c.out.property
  have cf : Commute h M.flip := Subgroup.mem_centralizer_singleton_iff.mp hm.1.1.1
  have iff : M.flip⁻¹=M.flip := Equiv.ext fun d => M.flip.injective (by simpa using (hp.1 d).1.symm)
  have sqf : M.flip^2=1 := Equiv.ext fun d => (hp.1 d).1
  have rev : h*M.turn*h⁻¹=M.turn⁻¹ := hm.2.1
  have flip : h*M.flip*h⁻¹=M.flip := by rw [cf.eq]; group
  have conj : q*face M*q⁻¹=(face M)⁻¹ := calc
    q*face M*q⁻¹ = M.flip*(h*M.turn*h⁻¹)*(h*M.flip*h⁻¹)*M.flip⁻¹ := by dsimp [q,face]; group
    _ = (face M)⁻¹ := by rw [rev,flip]; simp [face,iff,mul_assoc]; exact Equiv.ext fun d => (hp.1 d).1
  have fixed_edge : h^2=1 := by
    obtain ⟨sq,ct⟩ := NearMirror.mirror_order (n:=n) (by omega) c hm
    exact sq
  refine ⟨?_,conj,?_⟩
  · dsimp [q]; rw [cf.symm.mul_pow,sqf,fixed_edge,one_mul]
  · apply Finset.eq_of_subset_of_card_le
    · rintro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      have hr := (MirrorIsomorphism.reversing_root hp h cf rev).2.2
      have e := ((Finset.mem_filter.mp hx).2).conj (g:=q)
      rw [conj,Perm.sameCycle_inv] at e
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr.symm.trans e⟩
    · rw [Finset.card_image_of_injective _ q.injective]

def pentagons (M : MapData) := (inside M).filter (fun F => F.card=5)

private theorem image_orbit {k} (p q : Perm (Fin k)) (conj : q*p*q⁻¹=p⁻¹) (x) :
    (OMA.S_oeis_a198014.orbit p x).image q = OMA.S_oeis_a198014.orbit p (q x) := by
  apply Finset.ext
  intro y
  simp only [OMA.S_oeis_a198014.orbit,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨v,hv,rfl⟩
    have eq := hv.conj (g:=q)
    rwa [conj,Perm.sameCycle_inv] at eq
  · intro hy
    refine ⟨q.symm y,?_,q.apply_symm_apply y⟩
    have back : q*p⁻¹*q⁻¹ = p := by simpa [mul_assoc] using congrArg Inv.inv conj
    have cq : q⁻¹*p*q=p⁻¹ := by nth_rw 1 [←back]; group
    have eq := hy.conj (g:=q⁻¹)
    simpa [cq,Perm.sameCycle_inv] using eq

private theorem on_pentagon {M : MapData} {q : Perm (Fin M.size)}
    (conj : q*face M*q⁻¹=(face M)⁻¹) (out : (outside M).image q=outside M)
    {F} (hf : F ∈ pentagons M) : F.image q ∈ pentagons M := by
  classical
  obtain ⟨hin,size⟩ := Finset.mem_filter.mp hf
  obtain ⟨notout,mem⟩ := Finset.mem_erase.mp hin
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp mem
  refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_,?_⟩,?_⟩
  · intro e
    exact notout (Finset.image_injective q.injective (e.trans out.symm))
  · exact Finset.mem_image.mpr ⟨q d,Finset.mem_univ _,(image_orbit _ q conj d).symm⟩
  · rwa [Finset.card_image_of_injective _ q.injective]

private theorem three_cases {α : Type*} [Fintype α] (size : Fintype.card α=3)
    (p : Perm α) (sq : p^2=1) :
    Nat.card {x : α // p x=x}=1 ∨ Nat.card {x : α // p x=x}=3 := by
  classical
  let e := Fintype.equivFinOfCardEq size
  let f := e.permCongrHom p
  have s : f^2=1 := by
    change (e.permCongrHom p)^2=1
    rw [←map_pow,sq,map_one]
  have finiteCheck : ∀ f : Perm (Fin 3), f^2=1 →
      (Finset.univ.filter fun x => f x = x).card=1 ∨
      (Finset.univ.filter fun x => f x = x).card=3 := by decide
  have eqc : Nat.card {x : α // p x=x} = (Finset.univ.filter fun x => f x = x).card := by
    let eqv : {x : α // p x=x} ≃ {y : Fin 3 // f y=y} :=
      e.subtypeEquiv (by intro x; change p x=x ↔ e.permCongr p (e x)=e x; simp)
    rw [Nat.card_congr eqv,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [eqc]
  exact finiteCheck f s

/-- One or all three interior pentagonal faces are setwise invariant under
the physical mirror on oriented face darts. -/
theorem fixed_pentagons {n} (hn : 0<n) (c : Classes (boundary n))
    (h : Perm (Fin c.out.val.size)) (hm : NearMirror.IsFlankMirror c h) :
    let M := c.out.val
    let q := M.flip*h
    let count := ((pentagons M).filter fun F => F.image q=F).card
    count=1 ∨ count=3 := by
  classical
  let M := c.out.val
  let q := M.flip*h
  let P := pentagons M
  obtain ⟨sq,conj,out⟩ := action_laws hn c h hm
  have on {F} (hf : F ∈ P) : F.image q ∈ P := on_pentagon conj out hf
  let f (s : ↥P) : ↥P := ⟨s.val.image q,on s.property⟩
  have invol : Function.Involutive f := by
    intro s
    apply Subtype.ext
    change (s.val.image q).image q=s.val
    rw [Finset.image_image]
    have eqn : (q ∘ q) = id := funext fun d => DFunLike.congr_fun sq d
    simp [eqn]
  let p := invol.toPerm f
  have op : p^2=1 := Equiv.ext invol
  have size : Fintype.card ↥P=3 := (Fintype.card_coe P).trans c.out.property.2.2.2.2.2.2.2.2.2.2.1
  have e : {s : ↥P // p s=s} ≃ ↥(P.filter fun F => F.image q=F) := by
    refine ⟨fun x => ⟨x.val.val,Finset.mem_filter.mpr ⟨x.val.property,congrArg Subtype.val x.property⟩⟩,
      fun x => ⟨⟨x.val,(Finset.mem_filter.mp x.property).1⟩,Subtype.ext (Finset.mem_filter.mp x.property).2⟩,
      fun _ => rfl,fun _ => rfl⟩
  have ans := three_cases size p op
  rwa [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe] at ans

/-- An invariant interior pentagon has exactly one edge whose two darts are
exchanged by the actual mirror. -/
theorem pentagon_axis {n} (hn : 0<n) (c : Classes (boundary n))
    (h : Perm (Fin c.out.val.size)) (hm : NearMirror.IsFlankMirror c h)
    (F : Finset (Fin c.out.val.size)) (pent : F ∈ pentagons c.out.val)
    (stable : F.image (c.out.val.flip*h)=F) :
    ∃! d : Fin c.out.val.size, d∈F ∧ h d=c.out.val.flip d := by
  classical
  let M := c.out.val
  let p := face M
  let q := M.flip*h
  obtain ⟨sq,conj,out⟩ := action_laws hn c h hm
  have inv (d) : q (q d)=d := DFunLike.congr_fun sq d
  have eqfix (d) : q d=d ↔ h d=M.flip d := by
    change M.flip (h d)=d ↔ h d=M.flip d
    exact ⟨fun e => M.flip.injective (e.trans (c.out.property.1 _).1.symm),
      fun e => e ▸ (c.out.property.1 _).1⟩
  change F.image q=F at stable
  let f (s : ↥F) : ↥F := ⟨q s.val,stable.le (Finset.mem_image_of_mem q s.property)⟩
  have invol : Function.Involutive f := fun s => Subtype.ext (inv s.val)
  let k := invol.toPerm f
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe F).trans (Finset.mem_filter.mp pent).2)
  let g := e.permCongrHom k
  have sqk : k^2=1 := Equiv.ext invol
  have sqg : g^2=1 := by change (e.permCongrHom k)^2=1; rw [←map_pow,sqk,map_one]
  have five : ∀ g : Perm (Fin 5), g^2=1 → ∃ i, g i=i := by decide +kernel
  obtain ⟨i,fix⟩ := five g sqg
  let d := e.symm i
  have e1 : e (k d)=i := by simpa [g,d,Equiv.permCongr_apply] using fix
  have fixed : q d.val=d.val := congrArg Subtype.val (e.injective (e1.trans (e.apply_symm_apply i).symm) : k d=d)
  refine ⟨d.val,⟨d.property,(eqfix _).1 fixed⟩,?_⟩
  intro v hv
  obtain ⟨root,_,hr⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_filter.mp pent).1).2
  have same {x} (hx : x∈F) : p.SameCycle root x :=
    (Finset.mem_filter.mp (hr.symm ▸ hx : x∈OMA.S_oeis_a198014.orbit p root)).2
  obtain ⟨j,mv⟩ := ((same d.property).symm.trans (same hv.1)).exists_nat_pow_eq
  change q*p*q⁻¹=p⁻¹ at conj
  have conjpow : q*p^j*q⁻¹=(p⁻¹)^j := by rw [←conj_pow,conj]
  have revpow : q*(p^j)=(p⁻¹)^j*q := mul_inv_eq_iff_eq_mul.mp conjpow
  have rev : q ((p^j) d.val) = (p⁻¹^j) (q d.val) := DFunLike.congr_fun revpow d.val
  have equal : (p^j) d.val=(p⁻¹^j) d.val := by
    rw [mv,(eqfix _).2 hv.2,fixed] at rev
    exact mv.trans rev
  have twice : (p^(2*j)) d.val=d.val := by
    rw [show 2*j=j+j by omega,pow_add,Perm.mul_apply,equal,inv_pow]
    exact (p^j).apply_symm_apply _
  have cyc : p.IsCycleOn F := by
    refine ⟨⟨fun x hx => ?_,p.injective.injOn,?_⟩,fun x hx y hy => (same hx).symm.trans (same hy)⟩
    · rw [←hr]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(same hx).apply_right⟩
    · intro x hx
      refine ⟨p.symm x,?_,p.apply_symm_apply x⟩
      rw [←hr]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(same hx).symm_apply_right⟩
  have div := (cyc.pow_apply_eq d.property).1 twice
  rw [(Finset.mem_filter.mp pent).2] at div
  have dj := (by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left div
  have eq : (p^j) d.val=d.val := (cyc.pow_apply_eq d.property).2 (by rwa [(Finset.mem_filter.mp pent).2])
  exact mv.symm.trans eq

#print axioms fixed_pentagons
#print axioms pentagon_axis
end
end InsideMirrors
