import PhysicalRoot

/-! STATUS: PARTIAL. Location of the unique exterior edge reversed by a mirror
of a near-symmetric three-pentagon nanocone. The two flanks and center are
measured in exterior darts from the start of the registered boundary word. -/
namespace NearAxis
open OMA.S_oeis_a198014 ConeCount ConeCount.NearSymmetric Equiv
open scoped Pointwise
noncomputable section

private theorem slide {G : Type*} [Group G] {p q : G} (h : p*q*p=q) (j : ℕ) :
    p^j*q*p^j=q := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc p^(j+1)*q*p^(j+1) = p*(p^j*q*p^j)*p := by nth_rw 1 [pow_succ' p j]; rw [pow_succ p j]; group
         _ = q := by rw [ih,h]

private theorem rimCycle (M : MapData) : (face M).IsCycleOn (outside M) := by
  let p := face M
  have mem u : u ∈ outside M ↔ p.SameCycle M.root u := by simp [outside,OMA.S_oeis_a198014.orbit,p]
  refine ⟨⟨fun _ hu => (mem _).2 ((mem _).1 hu).apply_right,p.injective.injOn,?_⟩,
    fun _ ha _ hb => ((mem _).1 ha).symm.trans ((mem _).1 hb)⟩
  intro y hy
  exact ⟨p.symm y,(mem _).2 ((mem _).1 hy).symm_apply_right,p.apply_symm_apply y⟩

/-- For an odd cyclic face a reversal exchanging positions a and b fixes
precisely the exterior position whose doubled index is a+b modulo its length. -/
private theorem odd_axis {M : MapData} (d : Fin M.size) (hd : d ∈ outside M)
    (q : Perm (Fin M.size)) (rev : face M*q*face M=q) (a b t : ℕ)
    (exch : q ((face M^a) d)=(face M^b) d)
    (cop : Nat.Coprime (outside M).card 2)
    (mid : Nat.ModEq (outside M).card (2*t) (a+b)) :
    ∀ e ∈ outside M, q e=e ↔ e=(face M ^ t) d := by
  let p := face M
  have tr (j : ℕ) : (p^j) (q ((p^j) d))=q d := DFunLike.congr_fun (slide rev j) d
  have shift : q d=(p^(a+b)) d := by
    rw [←tr a,exch,pow_add]; rfl
  have rule (s : ℕ) : q ((p^s) d)=(p^s) d ↔ Nat.ModEq (outside M).card (2*s) (a+b) := by
    rw [←(rimCycle M).pow_apply_eq_pow_apply hd]
    constructor
    · intro h
      calc (p^(2*s)) d = (p^s) ((p^s) d) := by rw [show 2*s=s+s by omega,pow_add]; rfl
           _ = (p^s) (q ((p^s) d)) := by rw [h]
           _ = (p^(a+b)) d := (tr s).trans shift
    · intro h
      apply (p^s).injective
      rw [tr,shift,←h,show 2*s=s+s by omega,pow_add]
      rfl
  intro e he
  have sam := ((Finset.mem_filter.mp hd).2).symm.trans (Finset.mem_filter.mp he).2
  obtain ⟨j,hj⟩ := sam.exists_nat_pow_eq
  subst e
  rw [rule,(rimCycle M).pow_apply_eq_pow_apply hd]
  exact ⟨fun x => (x.trans mid.symm).cancel_left_of_coprime cop,
    fun x => (x.mul_left 2).trans mid⟩

private theorem orientation {n} {M : MapData} (hp : IsPatch (boundary n) M)
    (h : Perm (Fin M.size)) (cf : Commute h M.flip) (rev : h*M.turn*h⁻¹=M.turn⁻¹) :
    face M*(M.flip*h)*face M=M.flip*h ∧
    ∀ d ∈ outside M, (M.flip*h) d ∈ outside M := by
  have iff : M.flip⁻¹ = M.flip := Equiv.ext fun d => M.flip.injective (by simpa using (hp.1 d).1.symm)
  have flip : h*M.flip*h⁻¹=M.flip := by rw [cf.eq]; group
  let q := M.flip*h
  have conj : q*face M*q⁻¹=(face M)⁻¹ := calc
    q*face M*q⁻¹ = M.flip*(h*M.turn*h⁻¹)*(h*M.flip*h⁻¹)*M.flip⁻¹ := by dsimp [q,face]; group
    _ = (face M)⁻¹ := by rw [rev,flip]; simp [face,iff,mul_assoc]; exact Equiv.ext fun d => (hp.1 d).1
  have root := (MirrorIsomorphism.reversing_root hp h cf rev).2.2
  refine ⟨?_,?_⟩
  · change face M*q*face M=q
    rw [mul_assoc,mul_inv_eq_iff_eq_mul.mp conj]; group
  · intro d hd
    have rel := ((Finset.mem_filter.mp hd).2).conj (g:=q)
    rw [conj,Perm.sameCycle_inv] at rel
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,root.symm.trans rel⟩

def first {M : MapData} (n : ℕ) (d : Fin M.size) : ℕ := by
  classical
  exact if boundaryWord M d=boundary n then 0 else (boundary n).length-2
def second {M : MapData} (n : ℕ) (d : Fin M.size) : ℕ := by
  classical
  exact if boundaryWord M d=boundary n then 2*n+1 else (boundary n).length-2-(2*n+1)
def axisIndex {M : MapData} (n : ℕ) (d : Fin M.size) : ℕ := by
  classical
  exact if boundaryWord M d=boundary n then 4*n+4 else 2*n+1

/-- The unique unsigned rim edge on the mirror axis. From the forward
calibration its exterior dart is at 4n+4, and in reverse calibration at 2n+1. -/
theorem axis_at {n} {M : MapData} (hp : IsPatch (boundary n) M) (d : Fin M.size)
    (hd : d∈outside M) (cal : boundaryWord M d=boundary n ∨ boundaryWord M d=(boundary n).reverse)
    (h : Perm (Fin M.size)) (cf : Commute h M.flip) (rev : h*M.turn*h⁻¹=M.turn⁻¹)
    (exchange : h • ({(face M^first (M:=M) n d) d,M.flip ((face M^first (M:=M) n d) d)} : Set _) =
      {(face M^second (M:=M) n d) d,M.flip ((face M^second (M:=M) n d) d)}) :
    ∀ e ∈ outside M, h e=M.flip e ↔ e=(face M^axisIndex (M:=M) n d) d := by
  classical
  let p := face M
  let a := first (M:=M) n d
  let b := second (M:=M) n d
  have len : (boundary n).length=6*n+7 := by
    rcases cal with e|e <;> have eqn := congrArg List.length e <;>
      simp [boundaryWord,NearMirror.outside_length hp] at eqn <;> omega
  obtain ⟨flip,pres⟩ := orientation hp h cf rev
  have onrim (j : ℕ) : (p^j) d ∈ outside M :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2.pow_right⟩
  have mem : h ((p^a) d) ∈ ({(p^b) d,M.flip ((p^b) d)} : Set _) := exchange ▸
    Set.smul_mem_smul_set (Set.mem_insert ((p^a) d) {M.flip ((p^a) d)})
  have exch : (M.flip*h) ((p^a) d)=(p^b) d := by
    rcases mem with e|e
    · exfalso
      apply NearMirror.flip_not_outside hp (onrim b)
      have x := pres _ (onrim a)
      change M.flip (h ((p^a) d)) ∈ outside M at x
      rwa [e] at x
    · change M.flip (h ((p^a) d))=_
      rw [show h ((p^a) d)=M.flip ((p^b) d) from e,(hp.1 _).1]
  have cop : Nat.Coprime (outside M).card 2 := by
    rw [NearMirror.outside_length hp,Nat.coprime_comm,Nat.coprime_two_left]
    exact ⟨3*n+3,by omega⟩
  have mid : Nat.ModEq (outside M).card (2*axisIndex (M:=M) n d) (a+b) := by
    rw [NearMirror.outside_length hp]
    simp only [a,b,first,second,axisIndex,len]
    by_cases he : boundaryWord M d=boundary n
    · simp only [if_pos he,zero_add]
      rw [show 2*(4*n+4)=(2*n+1)+(6*n+7) by omega]
      simp [Nat.ModEq]
    · simp only [if_neg he]
      rw [show (6*n+7-2)+(6*n+7-2-(2*n+1))=(2*(2*n+1))+(6*n+7) by omega]
      simp [Nat.ModEq]
  intro e he
  have r := odd_axis d hd _ flip _ _ _ exch cop mid e he
  change M.flip (h e)=e ↔ _ at r
  exact ⟨fun v => r.1 (v ▸ (hp.1 _).1),
    fun v => M.flip.injective ((r.2 v).trans (hp.1 e).1.symm)⟩

/-- Every mirror in the precise fixed-marking enumeration has the stated
axis at the calibrated anchor of the registered two-flank marking. -/
theorem canonical {n} (c : Classes (boundary n)) (h : Perm (Fin c.out.val.size))
    (hh : NearMirror.IsFlankMirror c h) :
    ∃ d ∈ outside c.out.val, (boundaryWord c.out.val d=boundary n ∨
      boundaryWord c.out.val d=(boundary n).reverse) ∧ ∀ e ∈ outside c.out.val,
      h e = c.out.val.flip e ↔ e = (face c.out.val ^ axisIndex (M:=c.out.val) n d) d := by
  classical
  have ex : ∃ z ∈ outside c.out.val, boundaryWord c.out.val z=boundary n ∨
      boundaryWord c.out.val z=(boundary n).reverse := c.out.property.2.2.2.2.2.2.2.2.2.2.2.2
  let d := Classical.choose ex
  have spec := Classical.choose_spec ex
  refine ⟨d,spec.1,spec.2,axis_at c.out.property d spec.1 spec.2 h
    (Subgroup.mem_centralizer_singleton_iff.mp hh.1.1.1) hh.2.1 ?_⟩
  have eqn := hh.2.2 (0 : Fin 2)
  have z : Equiv.swap (0:Fin 2) 1 0=1 := by decide
  change h • corners n c 0 = corners n c (Equiv.swap (0:Fin 2) 1 0) at eqn
  rw [z] at eqn
  simpa [corners,first,second,d,Fin.val_zero,Fin.val_one] using eqn

#print axioms axis_at
#print axioms canonical
end
end NearAxis
