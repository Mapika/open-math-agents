import TipCore
import Tip
/-! The unmarked side-one A197988 source class. -/
namespace NanoconeTipIso
open OMA.S_oeis_a197988 NanoconeRotation NanoconeTipWord NanoconeTipCore Equiv
open NanoconeTip (model)
set_option maxRecDepth 20000
private def label (M : MapData) (a : Fin M.size) : Fin 24 → Fin M.size :=
    ![u M a 0,u M a 1,u M a 2,u M a 3,u M a 4,u M a 5,u M a 6,u M a 7,u M a 8,M.flip (u M a 0),M.flip (u M a 1),M.flip (u M a 2),M.flip (u M a 3),M.flip (u M a 4),M.flip (u M a 5),M.flip (u M a 6),M.flip (u M a 7),M.flip (u M a 8),p M a 0,p M a 1,p M a 2,q M a 0,q M a 1,q M a 2]

private theorem eflip {M} (hp:IsPatch (boundary 1) M) (a) (i:Fin 24) :
    label M a (model.flip i)=M.flip (label M a i) := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (hp.1 (u M a 0)).1.symm
  · exact (hp.1 (u M a 1)).1.symm
  · exact (hp.1 (u M a 2)).1.symm
  · exact (hp.1 (u M a 3)).1.symm
  · exact (hp.1 (u M a 4)).1.symm
  · exact (hp.1 (u M a 5)).1.symm
  · exact (hp.1 (u M a 6)).1.symm
  · exact (hp.1 (u M a 7)).1.symm
  · exact (hp.1 (u M a 8)).1.symm
  · rfl
  · rfl
  · rfl
  · exact (hp.1 (p M a 0)).1.symm
  · exact (hp.1 (p M a 1)).1.symm
  · exact (hp.1 (p M a 2)).1.symm

private theorem eturn {M} (hp:IsPatch (boundary 1) M) {a} (ha:a∈outside M) (cub:degree M a=3)
    (rot:∀ j:Fin 3, M.turn (q M a j)=q M a (j+1)) (i:Fin 24) :
    label M a (model.turn i)=M.turn (label M a i) := by
  have dg:=anchored hp ha cub
  fin_cases i
  · rfl
  · exact (turnTwo hp ha (i:=0) (j:=1) (by decide) (dg 1)).symm
  · exact (turnTwo hp ha (i:=1) (j:=2) (by decide) (dg 2)).symm
  · rfl
  · exact (turnTwo hp ha (i:=3) (j:=4) (by decide) (dg 4)).symm
  · exact (turnTwo hp ha (i:=4) (j:=5) (by decide) (dg 5)).symm
  · rfl
  · exact (turnTwo hp ha (i:=6) (j:=7) (by decide) (dg 7)).symm
  · exact (turnTwo hp ha (i:=7) (j:=8) (by decide) (dg 8)).symm
  · exact (NanoconeTipWord.next hp ha 0).symm
  · exact (NanoconeTipWord.next hp ha 1).symm
  · exact (NanoconeTipWord.next hp ha 2).symm
  · exact (NanoconeTipWord.next hp ha 3).symm
  · exact (NanoconeTipWord.next hp ha 4).symm
  · exact (NanoconeTipWord.next hp ha 5).symm
  · exact (NanoconeTipWord.next hp ha 6).symm
  · exact (NanoconeTipWord.next hp ha 7).symm
  · exact (NanoconeTipWord.next hp ha 8).symm
  · exact (turnThree hp ha (i:=8) (j:=0) (by decide) (dg 0)).symm
  · exact (turnThree hp ha (i:=2) (j:=3) (by decide) (dg 3)).symm
  · exact (turnThree hp ha (i:=5) (j:=6) (by decide) (dg 6)).symm
  · exact (rot 0).symm
  · exact (rot 1).symm
  · exact (rot 2).symm

private theorem orbit_induction {M : MapData} {w} (hp : IsPatch w M) {A : Fin M.size → Prop}
    (turn : ∀ d, A d → A (M.turn d)) (flip : ∀ d,A d → A (M.flip d)) {s} (hs:A s) (y) : A y := by
  induction hp.2.2.2.1 s y with
  | refl => exact hs
  | tail _ adj ih =>
    rcases adj with r|rfl
    · obtain ⟨i,rfl⟩ := r.exists_nat_pow_eq;clear r
      induction i with
      | zero => simpa using ih
      | succ i IH => rw [pow_succ',Perm.mul_apply];exact turn _ IH
    · exact flip _ ih

private theorem only_zero {M} (hp:IsPatch (boundary 1) M) {a} (ha:a∈outside M) (cub:degree M a=3) :
    ∀ x:Fin 24, label M a 0=label M a x → (0:Fin 24)=x := by
  intro x e
  have U : u M a 0∈outside M := ha
  fin_cases x
  · rfl
  · have H := NanoconeTipWord.inj hp ha (show u M a 0=u M a 1 from e)
    exact False.elim ((by decide : (0:Fin 9) ≠ 1) H)
  · have H := NanoconeTipWord.inj hp ha (show u M a 0=u M a 2 from e)
    exact False.elim ((by decide : (0:Fin 9) ≠ 2) H)
  · have H := NanoconeTipWord.inj hp ha (show u M a 0=u M a 3 from e)
    exact False.elim ((by decide : (0:Fin 9) ≠ 3) H)
  · have H := NanoconeTipWord.inj hp ha (show u M a 0=u M a 4 from e)
    exact False.elim ((by decide : (0:Fin 9) ≠ 4) H)
  · have H := NanoconeTipWord.inj hp ha (show u M a 0=u M a 5 from e)
    exact False.elim ((by decide : (0:Fin 9) ≠ 5) H)
  · have H := NanoconeTipWord.inj hp ha (show u M a 0=u M a 6 from e)
    exact False.elim ((by decide : (0:Fin 9) ≠ 6) H)
  · have H := NanoconeTipWord.inj hp ha (show u M a 0=u M a 7 from e)
    exact False.elim ((by decide : (0:Fin 9) ≠ 7) H)
  · have H := NanoconeTipWord.inj hp ha (show u M a 0=u M a 8 from e)
    exact False.elim ((by decide : (0:Fin 9) ≠ 8) H)
  · change u M a 0=M.flip (u M a 0) at e
    exact False.elim (flip_not_outside hp (out ha 0) (e ▸ U))
  · change u M a 0=M.flip (u M a 1) at e
    exact False.elim (flip_not_outside hp (out ha 1) (e ▸ U))
  · change u M a 0=M.flip (u M a 2) at e
    exact False.elim (flip_not_outside hp (out ha 2) (e ▸ U))
  · change u M a 0=M.flip (u M a 3) at e
    exact False.elim (flip_not_outside hp (out ha 3) (e ▸ U))
  · change u M a 0=M.flip (u M a 4) at e
    exact False.elim (flip_not_outside hp (out ha 4) (e ▸ U))
  · change u M a 0=M.flip (u M a 5) at e
    exact False.elim (flip_not_outside hp (out ha 5) (e ▸ U))
  · change u M a 0=M.flip (u M a 6) at e
    exact False.elim (flip_not_outside hp (out ha 6) (e ▸ U))
  · change u M a 0=M.flip (u M a 7) at e
    exact False.elim (flip_not_outside hp (out ha 7) (e ▸ U))
  · change u M a 0=M.flip (u M a 8) at e
    exact False.elim (flip_not_outside hp (out ha 8) (e ▸ U))
  · change u M a 0=p M a 0 at e
    exact False.elim (pOff hp ha cub 0 (e ▸ U))
  · change u M a 0=p M a 1 at e
    exact False.elim (pOff hp ha cub 1 (e ▸ U))
  · change u M a 0=p M a 2 at e
    exact False.elim (pOff hp ha cub 2 (e ▸ U))
  · change u M a 0=q M a 0 at e
    exact False.elim (qOff hp ha cub 0 (e ▸ U))
  · change u M a 0=q M a 1 at e
    exact False.elim (qOff hp ha cub 1 (e ▸ U))
  · change u M a 0=q M a 2 at e
    exact False.elim (qOff hp ha cub 2 (e ▸ U))

private theorem carries {α β : Type} {f : α → β} (p : Perm α) (q : Perm β)
    (e:∀x,f (p x)=q (f x)) (x : α) (h:∀y,f x=f y → x=y) : ∀y,f (p x)=f y → p x=y := by
  intro y hy
  obtain ⟨v,rfl⟩ := p.surjective y
  rw [e,e] at hy
  exact congrArg p (h _ (q.injective hy))

theorem positive_model {M} (hp:IsPatch (boundary 1) M) :
    ∃ e : Fin model.size ≃ Fin M.size, (∀ d,e (model.flip d)=M.flip (e d)) ∧
    (∀ d,e (model.turn d)=M.turn (e d)) ∧ (face M).SameCycle (e model.root) M.root := by
  classical
  obtain ⟨a,ha,cub,rot⟩ := anchor hp
  let l:=label M a
  have F : ∀ i,l (model.flip i)=M.flip (l i) := eflip hp a
  have T : ∀ i,l (model.turn i)=M.turn (l i) := eturn hp ha cub rot
  have inj : Function.Injective l := by
    intro x
    exact orbit_induction (M:=model) NanoconeTip.valid (A:=fun x => ∀ y, l x=l y → x=y)
      (carries model.turn M.turn T) (carries model.flip M.flip F) (s:=0) (only_zero hp ha cub) x
  have surj : Function.Surjective l := by
    intro y
    apply orbit_induction hp (A:=fun y=>∃ i,l i=y) (s:=l 0) (hs:=⟨0,rfl⟩) (y:=y)
    · rintro _ ⟨i,rfl⟩;exact ⟨model.turn i,T i⟩
    · rintro _ ⟨i,rfl⟩;exact ⟨model.flip i,F i⟩
  let e := Equiv.ofBijective l ⟨inj,surj⟩
  exact ⟨e,F,T,(Finset.mem_filter.mp ha).2.symm⟩

theorem isomorphic {M} (hp:IsPatch (boundary 1) M) : Isomorphic model M := by
  obtain ⟨e,F,T,R⟩ := positive_model hp
  exact ⟨e,F,Or.inl ⟨T,R⟩⟩

theorem dart_count {M} (hp:IsPatch (boundary 1) M) : M.size=24 := by
  obtain ⟨e,_⟩ := positive_model hp
  simpa using (Fintype.card_congr e).symm

@[instance_reducible] noncomputable def unique_class : Unique (Classes (boundary 1)) := by
  classical
  let s : {M : MapData // IsPatch (boundary 1) M} := ⟨model,NanoconeTip.valid⟩
  refine ⟨⟨Quot.mk _ s⟩,?_⟩
  intro c;induction c using Quot.inductionOn with
  | _ c =>
      change Quot.mk (fun P Q : {M : MapData // IsPatch (boundary 1) M} => Isomorphic P.val Q.val) c = Quot.mk _ s
      symm;apply Quot.sound;exact (isomorphic c.property)

theorem first : Nat.card (Classes (boundary 1))=1 := by
  let := unique_class
  exact Nat.card_unique
theorem coefficient : PowerSeries.coeff 1 series = 1 := by
  simp [series,first ]
end NanoconeTipIso
#print axioms NanoconeTipIso.isomorphic
#print axioms NanoconeTipIso.first
#print axioms NanoconeTipIso.coefficient
