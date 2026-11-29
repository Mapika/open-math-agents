import Rotation
import NanoconeOrbits
/-! STATUS: PARTIAL. Relating the signed prior Burnside group's order-three
fixed markings to the canonical three-pentagon orbit lemma. -/
namespace NanoconeMarkedRotation
open OMA.S_oeis_a197988 ConeCount ConeCount.Symmetric NanoconeRotation Equiv MulAction
open scoped Pointwise
noncomputable section
private theorem anchor_exists (n : ℕ) (c : Classes (boundary n)) :
    ∃ d ∈ outside c.out.val, boundaryWord c.out.val d=boundary n ∨
      boundaryWord c.out.val d=(boundary n).reverse := c.out.property.2.2.2.2.2.2.2.2.2.2.2.2

private def anchor (n : ℕ) (c : Classes (boundary n)) := Classical.choose (anchor_exists n c)
private theorem on_rim (n : ℕ) (c : Classes (boundary n)) : anchor n c ∈ outside c.out.val :=
  (Classical.choose_spec (anchor_exists n c)).1

private def pos (n : ℕ) (c : Classes (boundary n)) (i : Fin 3) : ℕ := by
  classical
  exact if boundaryWord c.out.val (anchor n c)=boundary n then (2*n+1)*i.val
    else (boundary n).length-2-(2*n+1)*i.val
private def z (n : ℕ) (c : Classes (boundary n)) (i : Fin 3) :=
  (face c.out.val ^ pos n c i) (anchor n c)
private theorem corners_eq (n : ℕ) (c : Classes (boundary n)) (i : Fin 3) :
    corners n c i = {z n c i, c.out.val.flip (z n c i)} := rfl

private theorem outside_z (n : ℕ) (c : Classes (boundary n)) (i) : z n c i ∈ outside c.out.val :=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (on_rim n c)).2.pow_right⟩

private theorem exterior_dart (n) (c : Classes (boundary n)) {i u} (hu : u∈outside c.out.val)
    (edge : u ∈ corners n c i) : u=z n c i := by
  rw [corners_eq] at edge
  exact edge.resolve_right fun bad => flip_not_outside c.out.property (outside_z n c i) (bad ▸ hu)

private theorem boundary_length (n) (c : Classes (boundary n)) :
    (boundary n).length = 3*(2*n+1) := by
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
    have mem u : u ∈ outside c.out.val ↔ p.SameCycle d u := by simp [outside,OMA.S_oeis_a197988.orbit,p,d]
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

private theorem cube_of_lift {n} (hn : 0<n) (c : Classes (boundary n)) {s : Perm (Fin 3)}
    (rot : s*s ≠ 1) (hs : s ∈ symmetry n c) :
    ∃ k : Perm (Fin c.out.val.size), Commute k c.out.val.flip ∧ Commute k c.out.val.turn ∧
      k^3=1 ∧ k≠1 := by
  obtain ⟨h,hh,edge⟩ := hs
  let k := h^2
  obtain ⟨cf,ct⟩ := square_positive hh
  have ek (i : Fin 3) : k • corners n c i = corners n c ((s*s) i) := by
    simp [k,pow_two,mul_smul,edge,Perm.mul_apply]
  have eq3 : (s*s)^3=1 := by
    rw [←pow_two,←pow_mul]
    have H : s ^ Fintype.card (Perm (Fin 3)) = 1 := pow_card_eq_one
    simpa [Fintype.card_perm,Nat.factorial] using H
  have ep (j : ℕ) (i : Fin 3) : (k^j) • corners n c i = corners n c (((s*s)^j) i) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',pow_succ' (s*s),mul_smul,ih,ek]; rfl
  have outer := preserves_outside hn c.out.property (cf.pow_left 3) (ct.pow_left 3)
  have e0 := ep 3 0
  rw [eq3,Perm.one_apply] at e0
  have mem : (k^3) (z n c 0) ∈ corners n c 0 := e0 ▸
    Set.smul_mem_smul_set (show z n c 0 ∈ corners n c 0 from by rw [corners_eq]; exact Set.mem_insert _ _)
  refine ⟨k,cf,ct,dart_faithful c.out.property (cf.pow_left 3) (ct.pow_left 3)
    (exterior_dart n c (outer ▸ Finset.mem_image_of_mem _ (outside_z n c 0)) mem),?_⟩
  intro bad
  apply rot
  apply Equiv.ext
  intro i
  apply corners_inj hn c
  simpa [bad] using (ek i).symm

theorem fixed_class_lift {n} (hn : 0<n) {g : Perm (Fin 3)} (rot : g*g≠1)
    (v : fixed n g) :
    ∃ k : Perm (Fin v.1.out.val.size), Commute k v.1.out.val.flip ∧
      Commute k v.1.out.val.turn ∧ k^3=1 ∧ k≠1 := by
  obtain ⟨c,⟨q,hq⟩⟩ := v
  induction q using Quotient.inductionOn with
  | _ a =>
    change ((g*a : Perm (Fin 3)) : _ ⧸ symmetry n c) = a at hq
    have mem := QuotientGroup.eq.mp hq.symm
    let s := a⁻¹*g*a
    have hs : s ∈ symmetry n c := by simpa [s,mul_assoc] using mem
    have ne : s*s≠1 := by
      intro bad
      apply rot
      have eqn := congrArg (fun b => a*b*a⁻¹) bad
      simpa [s,mul_assoc] using eqn
    exact cube_of_lift hn c ne hs

theorem fixed_class_rim {n} (hn : 0<n) {g : Perm (Fin 3)} (rot : g*g≠1)
    (v : fixed n g) : ∀ F ∈ pentagons v.1.out.val, rim v.1.out.val F := by
  obtain ⟨k,cf,ct,ord,ne⟩ := fixed_class_lift hn rot v
  exact every_pentagon_on_rim v.1.out.property cf ct (preserves_outside hn v.1.out.property cf ct) ord ne

end
end NanoconeMarkedRotation
#print axioms NanoconeMarkedRotation.fixed_class_rim
