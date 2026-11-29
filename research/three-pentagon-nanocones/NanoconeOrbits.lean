import OMAStatements.S_oeis_a197988
import OMAStatements.S_oeis_a198014

/-!
STATUS: PARTIAL. D. S. McNeil's three-pentagon nanocone enumerations, A197988
and A198014. For the canonical unoriented plane-map classes, use extending
corner permutations and orbit counting to reduce the proposed series to
geometric counts for marked templates, reflections, and order-three rotations.
The arithmetic progression of reflection-invariant first strips and its full
rational generating function are proved for every boundary size.
The signed written argument also establishes the remaining geometric counts.
The underlying spiral rules are due to Brinkmann and Van Cleemput and the
one-pentagon criterion is due to Graver--Graves--Graves.
-/

namespace ConeCount
open MulAction
open scoped Pointwise
noncomputable section

/-- Boundary permutations that lift to a symmetry of the embedded graph. -/
def liftGroup {α ι : Type*} (D : Subgroup (Equiv.Perm α)) (corners : ι → Set α) :
    Subgroup (Equiv.Perm ι) where
  carrier := {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}
  one_mem' := ⟨1, D.one_mem, fun i => by simp⟩
  mul_mem' := by
    rintro s t ⟨h,hh,hs⟩ ⟨k,hk,ht⟩
    exact ⟨h*k,D.mul_mem hh hk,fun i => by rw [mul_smul,ht,hs]; rfl⟩
  inv_mem' := by
    rintro s ⟨h,hh,hs⟩
    refine ⟨h⁻¹,D.inv_mem hh,fun i => ?_⟩
    have q := hs (s⁻¹ i)
    have e : s ((s⁻¹) i) = i := s.apply_symm_apply i
    rw [e] at q
    rw [←q,inv_smul_smul]

def mapGroup {α : Type*} (flip turn : Equiv.Perm α) (boundary : Set α) :
    Subgroup (Equiv.Perm α) :=
  Subgroup.centralizer {flip} ⊓
  (stabilizer (ConjAct (Equiv.Perm α)) ({turn,turn⁻¹} : Set (Equiv.Perm α))).comap
    (ConjAct.toConjAct : Equiv.Perm α ≃* ConjAct (Equiv.Perm α)).toMonoidHom ⊓
  stabilizer (Equiv.Perm α) boundary

def MarkedFixed {C G : Type*} [Group G] (H : C → Subgroup G) (g : G) :=
  Σ c : C, fixedBy (G ⧸ H c) g

theorem finite_of_identity {C G : Type*} [Group G] (H : C → Subgroup G)
    (hp : 0 < Nat.card (MarkedFixed H 1)) : Finite C := by
  let := (Nat.card_pos_iff.mp hp).2
  apply Finite.of_surjective (fun z : MarkedFixed H 1 => z.1)
  intro c
  exact ⟨⟨c,⟨(1:G),by simp⟩⟩,rfl⟩

theorem burnside {C G : Type*} [Finite C] [Group G] [Fintype G] (H : C → Subgroup G) :
    ∑ g : G, Nat.card (MarkedFixed H g) = Nat.card C * Nat.card G := by
  classical
  let := Fintype.ofFinite C
  have HB (c : C) : ∑ g : G, Nat.card (fixedBy (G ⧸ H c) g) = Nat.card G := by
    let A := G ⧸ H c
    have : Subsingleton (Quotient (orbitRel G A)) := by
      constructor
      intro x y
      induction x using Quotient.inductionOn with
      | _ x =>
        induction y using Quotient.inductionOn with
        | _ y =>
          apply Quotient.sound
          exact MulAction.exists_smul_eq G y x
    let := Fintype.ofFinite (Quotient (orbitRel G A))
    let (g:G) := Fintype.ofFinite (fixedBy A g)
    have h := sum_card_fixedBy_eq_card_orbits_mul_card_group G A
    simpa only [←Nat.card_eq_fintype_card, Nat.card_unique,one_mul] using h
  unfold MarkedFixed
  simp_rw [Nat.card_sigma]
  rw [Finset.sum_comm]
  simp_rw [HB]
  simp [Nat.card_eq_fintype_card]

end
end ConeCount

namespace ConeCount

def invols (k : ℕ) := Finset.univ.filter (fun g : Equiv.Perm (Fin k) => g ≠ 1 ∧ g*g = 1)
def rots (k : ℕ) := Finset.univ.filter (fun g : Equiv.Perm (Fin k) => g*g ≠ 1)
example : (invols 3).card = 3 := by decide
example : (rots 3).card = 2 := by decide

theorem group_count {C : Type*} (k : ℕ) (H : C → Subgroup (Equiv.Perm (Fin k)))
    (m r z : ℕ) (hp : 0 < m) (hi : Nat.card (MarkedFixed H 1) = m)
    (hr : ∀ s ∈ invols k, Nat.card (MarkedFixed H s) = r)
    (hz : ∀ s ∈ rots k, Nat.card (MarkedFixed H s) = z) :
    Finite C ∧ Nat.card C * k.factorial = m + (invols k).card * r + (rots k).card * z := by
  classical
  let := finite_of_identity H (hi ▸ hp)
  refine ⟨inferInstance,?_⟩
  have sum := burnside H
  have he : Finset.univ = ({1} : Finset (Equiv.Perm (Fin k))) ∪ invols k ∪ rots k := by
    ext s
    simp only [Finset.mem_univ,true_iff,Finset.mem_union,Finset.mem_singleton,invols,rots,
      Finset.mem_filter,true_and]
    by_cases a : s=1 <;> by_cases b : s*s=1 <;> tauto
  have d₁ : Disjoint ({1} : Finset (Equiv.Perm (Fin k))) (invols k) := by simp [invols]
  have d₂ : Disjoint (({1} : Finset (Equiv.Perm (Fin k))) ∪ invols k) (rots k) := by
    simp only [Finset.disjoint_left, Finset.mem_union,Finset.mem_singleton,invols,rots,
      Finset.mem_filter,Finset.mem_univ,true_and]
    rintro _ (rfl | ⟨_,h⟩) h' <;> simp_all
  rw [he,Finset.sum_union d₂,Finset.sum_union d₁,Finset.sum_singleton,hi,
    Finset.sum_congr rfl hr,Finset.sum_congr rfl hz] at sum
  simpa [Nat.card_eq_fintype_card,Fintype.card_perm] using sum.symm

theorem group_three {C : Type*} (H : C → Subgroup (Equiv.Perm (Fin 3)))
    (m r z : ℕ) (hp : 0 < m) (hi : Nat.card (MarkedFixed H 1) = m)
    (hr : ∀ s ∈ invols 3, Nat.card (MarkedFixed H s) = r)
    (hz : ∀ s ∈ rots 3, Nat.card (MarkedFixed H s) = z) :
    Finite C ∧ Nat.card C * 6 = m + 3*r + 2*z := by
  have h := group_count 3 H m r z hp hi hr hz
  rwa [show (invols 3).card = 3 by decide, show (rots 3).card = 2 by decide] at h

theorem group_two {C : Type*} (H : C → Subgroup (Equiv.Perm (Fin 2)))
    (m r : ℕ) (hp : 0 < m) (hi : Nat.card (MarkedFixed H 1) = m)
    (hr : ∀ s ∈ invols 2, Nat.card (MarkedFixed H s) = r) :
    Finite C ∧ Nat.card C * 2 = m + r := by
  have hz : rots 2 = ∅ := by decide
  have h := group_count 2 H m r 0 hp hi hr (by simp [hz])
  simpa [show (invols 2).card = 1 by decide] using h

end ConeCount


namespace ConeCount.Symmetric
open OMA.S_oeis_a197988
noncomputable section

private theorem anchor_exists (n : ℕ) (c : Classes (boundary n)) :
    ∃ d ∈ outside c.out.val, boundaryWord c.out.val d = boundary n ∨
      boundaryWord c.out.val d = (boundary n).reverse := by
  have h := c.out.property
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := h
  exact q

/-- Unoriented break-edges at the starts of sides in the prescribed template.
In the unequal case these are the two edges flanking the short side. -/
def corners (n : ℕ) (c : Classes (boundary n)) (i : Fin 3) : Set (Fin c.out.val.size) := by
  classical
  let M := c.out.val
  let d := Classical.choose (anchor_exists n c)
  let j := (2*n+1) * i.val
  let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
  let z := (face M ^ k) d
  exact {z, M.flip z}

/-- Boundary permutations extending to full plane-map symmetries preserving the rim. -/
def symmetry (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 3)) :=
  liftGroup (mapGroup c.out.val.flip c.out.val.turn
    {z | z ∈ outside c.out.val ∨ c.out.val.flip z ∈ outside c.out.val}) (corners n c)

def fixed (n : ℕ) (g : Equiv.Perm (Fin 3)) := MarkedFixed (symmetry n) g

theorem count (n m r z : ℕ) (hm : 0 < m)
    (hi : Nat.card (fixed n 1) = m)
    (hr : ∀ s ∈ invols 3, Nat.card (fixed n s) = r)
    (hz : ∀ s ∈ rots 3, Nat.card (fixed n s) = z)
    : Finite (Classes (boundary n)) ∧ Nat.card (Classes (boundary n)) * 6 =
      m + 3*r + 2*z :=
  group_three (symmetry n) m r z hm hi hr hz

end
end ConeCount.Symmetric

namespace ConeCount.NearSymmetric
open OMA.S_oeis_a198014
noncomputable section

private theorem anchor_exists (n : ℕ) (c : Classes (boundary n)) :
    ∃ d ∈ outside c.out.val, boundaryWord c.out.val d = boundary n ∨
      boundaryWord c.out.val d = (boundary n).reverse := by
  have h := c.out.property
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := h
  exact q

/-- Unoriented break-edges at the starts of sides in the prescribed template.
In the unequal case these are the two edges flanking the short side. -/
def corners (n : ℕ) (c : Classes (boundary n)) (i : Fin 2) : Set (Fin c.out.val.size) := by
  classical
  let M := c.out.val
  let d := Classical.choose (anchor_exists n c)
  let j := (2*n+1) * i.val
  let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
  let z := (face M ^ k) d
  exact {z, M.flip z}

/-- Boundary permutations extending to full plane-map symmetries preserving the rim. -/
def symmetry (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 2)) :=
  liftGroup (mapGroup c.out.val.flip c.out.val.turn
    {z | z ∈ outside c.out.val ∨ c.out.val.flip z ∈ outside c.out.val}) (corners n c)

def fixed (n : ℕ) (g : Equiv.Perm (Fin 2)) := MarkedFixed (symmetry n) g

theorem count (n m r : ℕ) (hm : 0 < m)
    (hi : Nat.card (fixed n 1) = m)
    (hr : ∀ s ∈ invols 2, Nat.card (fixed n s) = r)
    : Finite (Classes (boundary n)) ∧ Nat.card (Classes (boundary n)) * 2 =
      m + r :=
  group_two (symmetry n) m r hm hi hr

end
end ConeCount.NearSymmetric


/-! Counts of the possible reflection-invariant first strips after reducing a three-pentagon
boundary to sides (s,t,t). The graph-theoretic reduction to these strips is a separate input. -/
namespace ConeCount.Reflection

def five (a b c d e : ℕ) : Prop :=
  a ≤ c+d ∧ b ≤ d+e ∧ c ≤ e+a ∧ d ≤ a+b ∧ e ≤ b+c

instance (a b c d e : ℕ) : Decidable (five a b c d e) := by
  unfold five
  infer_instance

def pairs (s t : ℕ) : Finset ℕ :=
  (Finset.range ((s+1)/2)).filter fun y => five y (s-2*y-1) y (t-1) (t-1)

theorem pairs_interval (s t : ℕ) (ht : 0 < t) :
    pairs s t = Finset.Ico ((s+2)/2-t) (min ((s+1)/2) (s+1-t)) := by
  ext y
  simp [pairs,five]
  omega

theorem kite (a b : ℕ) :
    ((Finset.Icc 1 b).filter (fun y => y ≤ a)).card * 2 = 2 * min a b := by
  rw [show (Finset.Icc 1 b).filter (fun y => y ≤ a) = Finset.Icc 1 (min a b) by
    ext i; simp; omega]
  simp [mul_comm]

def total (s t : ℕ) : ℕ :=
  (if s%2=0 then 2*min (s/2) (t-1) + (if t ≤ s/2 then 1 else 0) else 0) +
    (pairs s t).card

theorem total_even (w t : ℕ) (ht : 0 < t) :
    total (2*w) t =
      if t ≤ w then 3*t-2 else 2*w + (2*w+1-t) := by
  simp [total,pairs_interval _ _ ht]
  split_ifs <;> omega

theorem total_odd (w t : ℕ) (ht : 0 < t) :
    total (2*w+1) t = min t (2*w+2-t) := by
  simp [total,pairs_interval _ _ ht]
  omega

end ConeCount.Reflection

namespace ConeCount.Reflection

structure Line where
  evenSlope : ℤ
  evenConstant : ℤ
  oddSlope : ℤ
  oddConstant : ℤ

def Line.value (l : Line) (t : ℕ) : ℤ :=
  if t % 2 = 0 then l.evenSlope*t+l.evenConstant else l.oddSlope*t+l.oddConstant

def Line.integral (l : Line) (k : ℕ) : ℤ :=
  let e : ℤ := (k/2 : ℕ)
  let o : ℤ := ((k+1)/2 : ℕ)
  l.evenSlope*e*(e+1)+l.evenConstant*e + l.oddSlope*o^2+l.oddConstant*o

theorem integral_eq (l : Line) (k : ℕ) :
    ∑ j ∈ Finset.range k, l.value (j+1) = l.integral k := by
  induction k with
  | zero => simp [Line.integral]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    let a:=k/2
    by_cases p : k%2=0
    · have hk : k=2*a := by dsimp [a]; omega
      rw [hk]
      simp [Line.value,Line.integral,Nat.add_div, Nat.mul_comm 2 a]
      ring
    · have hk : k=2*a+1 := by dsimp [a]; omega
      rw [hk]
      have a1 : (2*a+1)/2 = a := by omega
      have a2 : (2*a+1+1)/2 = a+1 := by omega
      have a3 : (2*a+1+1+1)/2 = a+1 := by omega
      have a4 : (2*a+1+1)%2 = 0 := by omega
      simp only [Line.value,Line.integral,a1,a2,a3,a4,if_true,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
      ring

def lower (e : ℕ) : Line :=
  if e=0 then ⟨3,-2,1,0⟩ else ⟨1,0,3,-2⟩

def upper (e N : ℕ) : Line :=
  if e=0 then ⟨-3,2*(N:ℤ)+1,-2,(N:ℤ)+1⟩ else ⟨-2,(N:ℤ)+1,-3,2*(N:ℤ)+1⟩

theorem value_strip (n e t : ℕ) (he : e ≤ 1) (h1 : 1 ≤ t) (ht : t ≤ n+e) :
    (total (2*n+e-t) t : ℤ) =
    if t ≤ (2*n+e)/3 then (lower e).value t else (upper e (2*n+e)).value t := by
  let s:=2*n+e-t
  let w:=s/2
  have hs : s + t = 2*n+e := by dsimp [s]; omega
  change (total s t : ℤ) = _
  by_cases ev : s%2=0
  · have hw : s=2*w := by dsimp [w]; omega
    rw [hw,total_even _ _ h1]
    dsimp [lower,upper,Line.value]
    split_ifs <;> dsimp <;> omega
  · have hw : s=2*w+1 := by dsimp [w]; omega
    rw [hw,total_odd _ _ h1]
    dsimp [lower,upper,Line.value]
    split_ifs <;> dsimp <;> push_cast <;> omega

def cumulative (n e : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n+e), (total (2*n+e-(j+1)) (j+1) : ℤ)

def closed (n e : ℕ) : ℤ :=
  let K := (2*n+e)/3
  (lower e).integral K + (upper e (2*n+e)).integral (n+e) - (upper e (2*n+e)).integral K

private theorem split_sum (f g : ℕ → ℤ) {k a : ℕ} (h : k ≤ a) :
    (∑ j ∈ Finset.range a, if j<k then f j else g j) =
    (∑ j ∈ Finset.range k, f j) + (∑ j ∈ Finset.range a, g j) - ∑ j ∈ Finset.range k, g j := by
  induction a, h using Nat.le_induction with
  | base => simp [Finset.sum_congr rfl (fun j (hj : j ∈ Finset.range k) => if_pos (Finset.mem_range.mp hj))]
  | succ a ha ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ]
    simp [ha.not_gt]
    ring

theorem cumulative_eq (n e : ℕ) (he : e ≤ 1) : cumulative n e = closed n e := by
  simp only [cumulative,closed]
  let k := (2*n+e)/3
  have h : k ≤ n+e := by dsimp [k]; omega
  rw [←integral_eq,←integral_eq,←integral_eq,←split_sum _ _ h]
  apply Finset.sum_congr rfl
  intro j hj
  simpa [k,Nat.succ_le_iff] using value_strip n e (j+1) he (by omega) (Finset.mem_range.mp hj)
end ConeCount.Reflection

namespace ConeCount.Reflection

/-- Explicit quadratic on each of the six residues, before subtracting the preceding size. -/
def polynomial (e d : ℕ) (k : ℤ) : ℤ :=
  27*k^2 + (match e,d with
    | 0,0 => 1*k+0
    | 0,1 => 7*k+1
    | 0,2 => 19*k+4
    | 0,3 => 25*k+6
    | 0,4 => 37*k+13
    | 0,5 => 43*k+18
    | 1,0 => 7*k+0
    | 1,1 => 13*k+1
    | 1,2 => 25*k+5
    | 1,3 => 31*k+9
    | 1,4 => 43*k+16
    | 1,5 => 49*k+22
    | _,_ => 0)

theorem period6 (k e d : ℕ) (he : e ≤ 1) (hd : d < 6) :
    cumulative (6*k+d) e = polynomial e d k := by
  rw [cumulative_eq _ _ he]
  interval_cases e <;> interval_cases d
  · have h : (2*(6*k+0)+0)/3 = 4*k+0 := by omega
    unfold closed
    dsimp only
    rw [h]
    unfold Line.integral
    have a : (4*k+0)/2=2*k+0 := by omega
    have b : (4*k+0+1)/2=2*k+0 := by omega
    have c : (6*k+0+0)/2=3*k+0 := by omega
    have f : (6*k+0+0+1)/2=3*k+0 := by omega
    simp only [a,b,c,f]
    norm_num [lower,upper,polynomial]; push_cast; ring
  · have h : (2*(6*k+1)+0)/3 = 4*k+0 := by omega
    unfold closed
    dsimp only
    rw [h]
    unfold Line.integral
    have a : (4*k+0)/2=2*k+0 := by omega
    have b : (4*k+0+1)/2=2*k+0 := by omega
    have c : (6*k+1+0)/2=3*k+0 := by omega
    have f : (6*k+1+0+1)/2=3*k+1 := by omega
    simp only [a,b,c,f]
    norm_num [lower,upper,polynomial]; push_cast; ring
  · have h : (2*(6*k+2)+0)/3 = 4*k+1 := by omega
    unfold closed
    dsimp only
    rw [h]
    unfold Line.integral
    have a : (4*k+1)/2=2*k+0 := by omega
    have b : (4*k+1+1)/2=2*k+1 := by omega
    have c : (6*k+2+0)/2=3*k+1 := by omega
    have f : (6*k+2+0+1)/2=3*k+1 := by omega
    simp only [a,b,c,f]
    norm_num [lower,upper,polynomial]; push_cast; ring
  · have h : (2*(6*k+3)+0)/3 = 4*k+2 := by omega
    unfold closed
    dsimp only
    rw [h]
    unfold Line.integral
    have a : (4*k+2)/2=2*k+1 := by omega
    have b : (4*k+2+1)/2=2*k+1 := by omega
    have c : (6*k+3+0)/2=3*k+1 := by omega
    have f : (6*k+3+0+1)/2=3*k+2 := by omega
    simp only [a,b,c,f]
    norm_num [lower,upper,polynomial]; push_cast; ring
  · have h : (2*(6*k+4)+0)/3 = 4*k+2 := by omega
    unfold closed
    dsimp only
    rw [h]
    unfold Line.integral
    have a : (4*k+2)/2=2*k+1 := by omega
    have b : (4*k+2+1)/2=2*k+1 := by omega
    have c : (6*k+4+0)/2=3*k+2 := by omega
    have f : (6*k+4+0+1)/2=3*k+2 := by omega
    simp only [a,b,c,f]
    norm_num [lower,upper,polynomial]; push_cast; ring
  · have h : (2*(6*k+5)+0)/3 = 4*k+3 := by omega
    unfold closed
    dsimp only
    rw [h]
    unfold Line.integral
    have a : (4*k+3)/2=2*k+1 := by omega
    have b : (4*k+3+1)/2=2*k+2 := by omega
    have c : (6*k+5+0)/2=3*k+2 := by omega
    have f : (6*k+5+0+1)/2=3*k+3 := by omega
    simp only [a,b,c,f]
    norm_num [lower,upper,polynomial]; push_cast; ring
  · have h : (2*(6*k+0)+1)/3 = 4*k+0 := by omega
    unfold closed
    dsimp only
    rw [h]
    unfold Line.integral
    have a : (4*k+0)/2=2*k+0 := by omega
    have b : (4*k+0+1)/2=2*k+0 := by omega
    have c : (6*k+0+1)/2=3*k+0 := by omega
    have f : (6*k+0+1+1)/2=3*k+1 := by omega
    simp only [a,b,c,f]
    norm_num [lower,upper,polynomial]; push_cast; ring
  · have h : (2*(6*k+1)+1)/3 = 4*k+1 := by omega
    unfold closed
    dsimp only
    rw [h]
    unfold Line.integral
    have a : (4*k+1)/2=2*k+0 := by omega
    have b : (4*k+1+1)/2=2*k+1 := by omega
    have c : (6*k+1+1)/2=3*k+1 := by omega
    have f : (6*k+1+1+1)/2=3*k+1 := by omega
    simp only [a,b,c,f]
    norm_num [lower,upper,polynomial]; push_cast; ring
  · have h : (2*(6*k+2)+1)/3 = 4*k+1 := by omega
    unfold closed
    dsimp only
    rw [h]
    unfold Line.integral
    have a : (4*k+1)/2=2*k+0 := by omega
    have b : (4*k+1+1)/2=2*k+1 := by omega
    have c : (6*k+2+1)/2=3*k+1 := by omega
    have f : (6*k+2+1+1)/2=3*k+2 := by omega
    simp only [a,b,c,f]
    norm_num [lower,upper,polynomial]; push_cast; ring
  · have h : (2*(6*k+3)+1)/3 = 4*k+2 := by omega
    unfold closed
    dsimp only
    rw [h]
    unfold Line.integral
    have a : (4*k+2)/2=2*k+1 := by omega
    have b : (4*k+2+1)/2=2*k+1 := by omega
    have c : (6*k+3+1)/2=3*k+2 := by omega
    have f : (6*k+3+1+1)/2=3*k+2 := by omega
    simp only [a,b,c,f]
    norm_num [lower,upper,polynomial]; push_cast; ring
  · have h : (2*(6*k+4)+1)/3 = 4*k+3 := by omega
    unfold closed
    dsimp only
    rw [h]
    unfold Line.integral
    have a : (4*k+3)/2=2*k+1 := by omega
    have b : (4*k+3+1)/2=2*k+2 := by omega
    have c : (6*k+4+1)/2=3*k+2 := by omega
    have f : (6*k+4+1+1)/2=3*k+3 := by omega
    simp only [a,b,c,f]
    norm_num [lower,upper,polynomial]; push_cast; ring
  · have h : (2*(6*k+5)+1)/3 = 4*k+3 := by omega
    unfold closed
    dsimp only
    rw [h]
    unfold Line.integral
    have a : (4*k+3)/2=2*k+1 := by omega
    have b : (4*k+3+1)/2=2*k+2 := by omega
    have c : (6*k+5+1)/2=3*k+3 := by omega
    have f : (6*k+5+1+1)/2=3*k+3 := by omega
    simp only [a,b,c,f]
    norm_num [lower,upper,polynomial]; push_cast; ring
end ConeCount.Reflection

namespace ConeCount.Reflection

theorem cumulative_qp (n e : ℕ) (he : e ≤ 1) :
    cumulative n e = polynomial e (n % 6) ((n / 6 : ℕ) : ℤ) := by
  have h := period6 (n/6) e (n%6) he (Nat.mod_lt _ (by decide))
  have hk : 6 * (n/6) + n%6 = n := by omega
  rw [hk] at h
  exact h

def delta (e : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => cumulative (j+1) e - cumulative j e

set_option maxHeartbeats 2000000 in
theorem recur (n e : ℕ) (he : e ≤ 1) :
    delta e (n+7)+delta e (n+6)-delta e (n+5)-2*delta e (n+4)-
      delta e (n+3)+delta e (n+2)+delta e (n+1) = 0 := by
  let k:=n/6
  let d:=n%6
  have hd : d<6 := Nat.mod_lt _ (by decide)
  have hn : n=6*k+d := by dsimp [d,k]; omega
  rw [hn]
  simp only [delta,cumulative_qp _ _ he,Nat.add_assoc]
  interval_cases e <;> interval_cases d <;>
    simp only [Nat.mul_add_div (m:=6) (by decide),Nat.mul_add_mod] <;>
    norm_num [polynomial,Nat.mul_add_div (m:=6) (by decide),Nat.mul_add_mod] <;> ring

end ConeCount.Reflection

namespace ConeCount.Series
open PowerSeries

noncomputable def seq (a : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n=0 then 0 else (a n : ℚ)

private theorem idx : seq id * (1-X)^2 = X := by
  have hc (n : ℕ) : coeff n (seq id) = (n:ℚ) := by
    by_cases h : n=0 <;> simp [seq, h]
  rw [show (1-(X:PowerSeries ℚ))^2 = 1-X-X+X^2 by ring, mul_add, mul_sub, mul_sub, mul_one]
  ext n
  have h1 (j : ℕ) : coeff j (seq id * X) =
      if 1≤j then coeff (j-1) (seq id) else 0 := by
    simpa using coeff_mul_X_pow' (seq id) 1 j
  simp only [map_add,map_sub,h1,coeff_mul_X_pow',coeff_X,hc]
  cases n with
  | zero => norm_num
  | succ n =>
    cases n with
    | zero => norm_num
    | succ n => simp

noncomputable def denI : PowerSeries ℚ := (1-X)^4*(1+X+X^2)
noncomputable def denR : PowerSeries ℚ := (1-X)^2*(1+X)^2*(1+X+X^2)

/-- Exact symmetric generating function follows from the three geometric fixed classes.
The hypotheses for the first two classes are their directed and reflected series. -/
theorem symmetric (m r : ℕ → ℕ)
    (hi : ∀ n, 0 < n → 0 < m n ∧ Nat.card (Symmetric.fixed n 1) = m n)
    (hr : ∀ n, 0 < n → ∀ g ∈ invols 3, Nat.card (Symmetric.fixed n g) = r n)
    (hz : ∀ n, 0 < n → ∀ g ∈ rots 3, Nat.card (Symmetric.fixed n g) = n)
    (MI : seq m * denI = X*(X^4+2*X^3+6*X^2+2*X+1))
    (RR : seq r * denR = X*(2*X^5+3*X^4+4*X^3+4*X^2+4*X+1)) :
    type_of% @OMA.S_oeis_a197988.main := by
  have h n (hn : 0 < n) := Symmetric.count n (m n) (r n) n (hi n hn).1 (hi n hn).2
    (hr n hn) (hz n hn)
  refine ⟨fun n hn => (h n hn).1, ?_⟩
  have a : (6:ℕ) • OMA.S_oeis_a197988.series = seq m + (3:ℕ) • seq r + (2:ℕ) • seq id := by
    ext n
    simp only [map_nsmul,map_add,OMA.S_oeis_a197988.series,seq,coeff_mk,id_eq]
    by_cases hn : n=0
    · simp [hn]
    · simp only [if_neg hn,nsmul_eq_mul,Nat.cast_ofNat]
      exact_mod_cast (by simpa [mul_comm] using (h n (Nat.pos_of_ne_zero hn)).2)
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at a
  unfold denI at MI
  unfold denR at RR
  apply mul_left_cancel₀ (a := (6:PowerSeries ℚ)) (by
    intro h
    have bad : (6:ℚ) = 0 := calc
      _ = (constantCoeff (R:=ℚ)) (6:PowerSeries ℚ) := (map_ofNat _ _).symm
      _ = 0 := by rw [h,map_zero]
    norm_num at bad)
  linear_combination ((1-X)^4*(1+X)^2*(1+X+X^2))*a +
    ((1+X)^2)*MI + (3*(1-X)^2)*RR +
    (2*(1-X)^2*(1+X)^2*(1+X+X^2))*idx

theorem nearSymmetric (m r : ℕ → ℕ)
    (hi : ∀ n, 0 < n → 0 < m n ∧ Nat.card (NearSymmetric.fixed n 1) = m n)
    (hr : ∀ n, 0 < n → ∀ g ∈ invols 2, Nat.card (NearSymmetric.fixed n g) = r n)
    (MI : seq m * denI = X*(X^3+5*X^2+3*X+3))
    (RR : seq r * denR = X*(5*X^3+7*X^2+5*X+1)) :
    type_of% @OMA.S_oeis_a198014.main := by
  have h n (hn : 0 < n) := NearSymmetric.count n (m n) (r n) (hi n hn).1 (hi n hn).2 (hr n hn)
  refine ⟨fun n hn => (h n hn).1, ?_⟩
  have a : (2:ℕ) • OMA.S_oeis_a198014.series = seq m + seq r := by
    ext n
    simp only [map_nsmul,map_add,OMA.S_oeis_a198014.series,seq,coeff_mk]
    by_cases hn : n=0
    · simp [hn]
    · simp only [if_neg hn,nsmul_eq_mul,Nat.cast_ofNat]
      exact_mod_cast (by simpa [mul_comm] using (h n (Nat.pos_of_ne_zero hn)).2)
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at a
  unfold denI at MI
  unfold denR at RR
  apply mul_left_cancel₀ (a := (2:PowerSeries ℚ)) (by
    intro h
    have bad : (2:ℚ) = 0 := calc
      _ = (constantCoeff (R:=ℚ)) (2:PowerSeries ℚ) := (map_ofNat _ _).symm
      _ = 0 := by rw [h,map_zero]
    norm_num at bad)
  linear_combination ((1-X)^4*(1+X)^2*(1+X+X^2))*a +
    ((1+X)^2)*MI + ((1-X)^2)*RR
end ConeCount.Series

namespace ConeCount.Reflection
open PowerSeries

noncomputable def F (e : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => (delta e n : ℚ)

noncomputable def target (e : ℕ) : PowerSeries ℚ :=
  if e=0 then X+(4:ℕ)•X^2+(4:ℕ)•X^3+(4:ℕ)•X^4+(3:ℕ)•X^5+(2:ℕ)•X^6 else X+(5:ℕ)•X^2+(7:ℕ)•X^3+(5:ℕ)•X^4

private theorem output_coeff (e k : ℕ) :
    coeff k (target e) = (if k=1 then 1 else 0)+
      (if k=2 then (if e=0 then 4 else 5) else 0)+
      (if k=3 then (if e=0 then 4 else 7) else 0)+
      (if k=4 then (if e=0 then 4 else 5) else 0)+
      (if k=5 ∧ e=0 then 3 else 0)+(if k=6 ∧ e=0 then 2 else 0) := by
  by_cases he : e=0 <;>
    simp only [target,he,if_true,if_false,map_add,map_nsmul,coeff_X_pow,coeff_X] <;>
    split_ifs <;> simp_all

/-- Exact rational series of subtracted reflection strips, with both exceptional tiny sizes. -/
theorem generating (e : ℕ) (he : e ≤ 1) : F e * Series.denR = target e := by
  have d : Series.denR = 1+X-X^2-2*X^3-X^4+X^5+X^6 := by unfold Series.denR; ring
  have h0 (j : ℕ) : coeff j (F e) = (delta e j : ℚ) := by simp [F]
  have h1 (j : ℕ) : coeff j (F e * X) =
      if 1≤j then coeff (j-1) (F e) else 0 := by simpa using coeff_mul_X_pow' (F e) 1 j
  ext k
  rw [d,show (F e)*(1+X-X^2-2*X^3-X^4+X^5+X^6) =
      (F e)+(F e)*X-(F e)*X^2-(2:ℕ) • ((F e)*X^3)-(F e)*X^4+(F e)*X^5+(F e)*X^6 by
        simp [nsmul_eq_mul]; ring, output_coeff]
  simp only [map_add,map_sub,h1,coeff_mul_X_pow',h0,nsmul_eq_mul,Nat.cast_ofNat]
  have two (p : PowerSeries ℚ) : coeff k (2*p) = 2*coeff k p := by
    rw [←map_ofNat (PowerSeries.C (R:=ℚ)) 2,coeff_C_mul]
  simp only [two,coeff_mul_X_pow',h0]
  by_cases h : k<7
  · interval_cases k <;> interval_cases e <;>
      norm_num [delta,cumulative_qp _ _ he,polynomial]
  · obtain ⟨n,rfl⟩ : ∃ n, k=n+7 := ⟨k-7,by omega⟩
    simp only [show 1≤n+7 by omega,show 2≤n+7 by omega,show 3≤n+7 by omega,
      show 4≤n+7 by omega,show 5≤n+7 by omega,show 6≤n+7 by omega,if_true]
    have rr : (delta e (n+7):ℚ)+delta e (n+6)-delta e (n+5)-2*delta e (n+4)-
        delta e (n+3)+delta e (n+2)+delta e (n+1) = 0 := by exact_mod_cast recur n e he
    simpa using rr

end ConeCount.Reflection

namespace ConeCount
open PowerSeries

private theorem identifies (e : ℕ) {r : ℕ → ℕ}
    (h : ∀ n, 0 < n → (r n : ℤ)=Reflection.delta e n) :
    Series.seq r = Reflection.F e := by
  ext n
  rw [Reflection.F,Series.seq,coeff_mk,coeff_mk]
  cases n with
  | zero => simp [Reflection.delta]
  | succ n =>
    simp only [Nat.succ_ne_zero,if_false]
    exact_mod_cast h (n+1) (by omega)

theorem Symmetric.from_strips
    (hi : ∀ n, 0 < n → 0 < Nat.card (fixed n 1))
    (marked : Series.seq (fun n => Nat.card (fixed n 1)) * Series.denI =
      X*(X^4+2*X^3+6*X^2+2*X+1))
    (hr : ∀ n, 0 < n → ∀ g ∈ invols 3, (Nat.card (fixed n g) : ℤ) = Reflection.delta 0 n)
    (hz : ∀ n, 0 < n → ∀ g ∈ rots 3, Nat.card (fixed n g) = n) :
    type_of% @OMA.S_oeis_a197988.main := by
  let s := Equiv.swap (0:Fin 3) 1
  have hs : s ∈ invols 3 := by decide
  let r := fun n => Nat.card (fixed n s)
  refine Series.symmetric _ r (fun n hn => ⟨hi n hn,rfl⟩) ?_ hz marked ?_
  · intro n hn g hg
    exact_mod_cast (hr n hn g hg).trans (hr n hn s hs).symm
  · rw [identifies 0 (fun n hn => hr n hn s hs), Reflection.generating 0 (by decide)]
    simp [Reflection.target,nsmul_eq_mul]; ring

theorem NearSymmetric.from_strips
    (hi : ∀ n, 0 < n → 0 < Nat.card (fixed n 1))
    (marked : Series.seq (fun n => Nat.card (fixed n 1)) * Series.denI =
      X*(X^3+5*X^2+3*X+3))
    (hr : ∀ n, 0 < n → ∀ g ∈ invols 2, (Nat.card (fixed n g) : ℤ) = Reflection.delta 1 n) :
    type_of% @OMA.S_oeis_a198014.main := by
  let s := Equiv.swap (0:Fin 2) 1
  have hs : s ∈ invols 2 := by decide
  let r := fun n => Nat.card (fixed n s)
  refine Series.nearSymmetric _ r (fun n hn => ⟨hi n hn,rfl⟩) ?_ marked ?_
  · intro n hn g hg
    exact_mod_cast (hr n hn g hg).trans (hr n hn s hs).symm
  · rw [identifies 1 (fun n hn => hr n hn s hs), Reflection.generating 1 (by decide)]
    simp [Reflection.target,nsmul_eq_mul]; ring
end ConeCount

#print axioms ConeCount.Symmetric.from_strips
#print axioms ConeCount.NearSymmetric.from_strips
#print axioms ConeCount.Reflection.generating
