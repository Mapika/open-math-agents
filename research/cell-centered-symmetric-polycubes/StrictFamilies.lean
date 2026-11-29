import OMAStatements.S_oeis_a377334

/-!
# Strictness in two residue classes for cell-centered symmetric polycubes
For m congruent to 2 modulo 6 from 44, or to 4 modulo 6 from 88, the
registered count strictly decreases from m to m+1. Four finite seeds are
listed as reverse spanning-tree traversals of actual cells. Connectedness,
invariance under three generators of the signed permutation group, the
radius, and avoidance of the nearest axial cells are checked in the kernel.
The sharpness examples one step of six below each threshold also appear in
von Brömssen's original table at https://oeis.org/A377334.
-/

namespace CellPolycube
open OMA.S_oeis_a377334

def cycle : Equiv.Perm (Fin 3) := Equiv.addRight 1

def rot (p : Cell) : Cell := fun i => p (cycle i)

private theorem rot_mem {S : Finset Cell} (h : FullySymmetric S) {p} (hp : p ∈ S) :
    rot p ∈ S := by
  change (fun i => p (cycle i)) ∈ S
  exact h p hp cycle (fun _ => false)

private theorem rot_three (p : Cell) : rot (rot (rot p)) = p := by
  funext i
  fin_cases i <;> rfl

theorem neg_mem {S : Finset Cell} (h : FullySymmetric S) {p} (hp : p ∈ S) :
    -p ∈ S := by
  change (fun i => -p i) ∈ S
  exact h p hp (Equiv.refl _) (fun _ => true)

theorem zero_mem {S : Finset Cell} (h : FullySymmetric S) (ho : ¬ 2 ∣ S.card) : 0 ∈ S := by
  classical
  let f : Equiv.Perm (↥S) :=
    ⟨fun p => ⟨-p.val, neg_mem h p.property⟩, fun p => ⟨-p.val, neg_mem h p.property⟩,
      fun p => Subtype.ext (neg_neg _), fun p => Subtype.ext (neg_neg _)⟩
  have ord : f ^ 2 ^ 1 = 1 := by
    ext p : 1
    apply Subtype.ext
    change - -p.val = p.val
    simp
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) (by simpa using ho) ord
  have he : -p.val = p.val := congrArg Subtype.val hp
  have hz : p.val = 0 := by
    funext j
    have := congrFun he j
    change -p.val j = p.val j at this
    change p.val j = 0
    omega
  exact hz ▸ p.property

theorem transform_ne_zero (p : Cell) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (hn : p ≠ 0) : (fun i => if s i then -p (σ i) else p (σ i)) ≠ 0 := by
  intro ht
  apply hn
  funext j
  have hh := congrFun ht (σ.symm j)
  cases hs : s (σ.symm j) <;> simpa [hs] using hh

theorem symmetric_erase {S : Finset Cell} (h : FullySymmetric S) : FullySymmetric (S.erase 0) := by
  intro p hp σ s
  obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hp
  exact Finset.mem_erase.mpr ⟨transform_ne_zero p σ s hn,h p hm σ s⟩

theorem exists_diagonal {S : Finset Cell} (h : FullySymmetric S) (hn : ¬ 3 ∣ S.card) :
    ∃ p ∈ S, ∀ j, p j = p 0 := by
  classical
  let f : Equiv.Perm (↥S) :=
    ⟨fun p => ⟨rot p.val, rot_mem h p.property⟩,
      fun p => ⟨rot (rot p.val), rot_mem h (rot_mem h p.property)⟩,
      fun p => Subtype.ext (rot_three _), fun p => Subtype.ext (rot_three _)⟩
  have ord : f ^ 3 ^ 1 = 1 := by
    ext p : 1
    apply Subtype.ext
    exact rot_three p.val
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 3) (n := 1) (by simpa using hn) ord
  have he : rot p.val = p.val := congrArg Subtype.val hp
  refine ⟨p.val,p.property,?_⟩
  intro j
  fin_cases j
  · rfl
  · exact congrFun he 0
  · exact (congrFun he 1).trans (congrFun he 0)

end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334
abbrev Step (S : Finset Cell) (x y : Cell) := x ∈ S ∧ y ∈ S ∧ FaceAdjacent x y
abbrev Reach (S : Finset Cell) := Relation.ReflTransGen (Step S)

def signed (s : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) (x : Cell) : Cell :=
  fun j => if s j then -x (σ j) else x (σ j)

private theorem adj_image (s : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) {x y : Cell}
    (ha : FaceAdjacent x y) : FaceAdjacent (signed s σ x) (signed s σ y) := by
  obtain ⟨i,hi,ht⟩ := ha
  refine ⟨σ.symm i,?_,?_⟩
  · cases hs : s (σ.symm i) <;> simp [signed,hs,neg_add_eq_sub,abs_sub_comm,hi] at *
  · intro j hj
    have he := ht (σ j) (fun eq => hj <| σ.injective (by simpa using eq))
    simp [signed,he]

theorem reach_image {S : Finset Cell} (h : FullySymmetric S)
    (s : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) {x y : Cell} (r : Reach S x y) :
    Reach S (signed s σ x) (signed s σ y) :=
  r.lift (signed s σ) (fun _ _ ⟨hx,hy,ha⟩ => ⟨h _ hx σ s,h _ hy σ s,adj_image s σ ha⟩)

theorem reach_rev {S : Finset Cell} {x y : Cell} (r : Reach S x y) : Reach S y x := by
  induction r with
  | refl => exact .refl
  | tail r hs ih =>
    rcases hs with ⟨hx,hy,i,hi,rest⟩
    exact ih.head ⟨hy,hx,i,by rwa [abs_sub_comm],fun j hj => (rest j hj).symm⟩

def axis (i : Fin 3) (s : ℤ) : Cell := fun j => if j=i then s else 0

theorem adj_axis {p : Cell} (h : FaceAdjacent 0 p) : ∃ i s, (s=1 ∨ s = -1) ∧ p=axis i s := by
  obtain ⟨i,hi,hr⟩ := h
  have hs : |p i| = 1 := by simpa using hi
  refine ⟨i,p i,by rcases le_total 0 (p i) with hu | hu <;> simp [abs_of_nonneg,abs_of_nonpos,hu] at hs <;> omega,?_⟩
  funext j
  by_cases he : j=i
  · simp [axis,he]
  · simpa [axis,he] using (hr j he).symm

theorem axis_reach {S : Finset Cell} {p d : Cell} (h : FullySymmetric S)
    (hd : ∀ j, d j = d 0) (hp : FaceAdjacent 0 p) (hr : Reach S p d) :
    ∀ q, FaceAdjacent 0 q → Reach S q d := by
  obtain ⟨i,s,hs,rfl⟩ := adj_axis hp
  have all : ∀ j : Fin 3, Reach S (axis j s) d := by
    intro j
    have r := reach_image h (fun _ => false) (Equiv.swap i j) hr
    have h1 : signed (fun _ => false) (Equiv.swap i j) (axis i s) = axis j s := by
      funext l
      simp [signed,axis,Equiv.swap_apply_eq_iff]
    have h2 : signed (fun _ => false) (Equiv.swap i j) d = d := by
      funext l
      simpa [signed] using (hd ((Equiv.swap i j) l)).trans (hd l).symm
    rwa [h1,h2] at r
  intro q hq
  obtain ⟨j,t,ht,rfl⟩ := adj_axis hq
  by_cases he : t=s
  · simpa [he] using all j
  have ht' : t = -s := by omega
  obtain ⟨k,hk⟩ := exists_ne j
  have r := reach_image h (fun l => decide (l=j)) (Equiv.refl _) ((all j).trans (reach_rev (all k)))
  have ef (l : Fin 3) : signed (fun u => decide (u=j)) (Equiv.refl _) (axis l s) =
      axis l (if l=j then -s else s) := by
    funext u
    by_cases hu : u=l <;> by_cases hq' : u=j <;> simp_all [signed,axis]
  rw [ef, ef, if_pos rfl, if_neg hk] at r
  simpa [ht'] using r.trans (all k)

theorem last_exit {S : Finset Cell} {p : Cell} (r : Reach S 0 p) (hn : p ≠ 0) :
    ∃ e, FaceAdjacent 0 e ∧ Reach (S.erase 0) e p := by
  induction r with
  | refl => exact False.elim (hn rfl)
  | @tail u v r hv ih =>
    by_cases hu : u=0
    · subst u
      exact ⟨v,hv.2.2,.refl⟩
    · obtain ⟨e,he,rr⟩ := ih hu
      exact ⟨e,he,rr.tail ⟨Finset.mem_erase.mpr ⟨hu,hv.1⟩,
        Finset.mem_erase.mpr ⟨hn,hv.2.1⟩,hv.2.2⟩⟩

theorem connected_erase {S : Finset Cell} (h : FullySymmetric S) (hc : FaceConnected S)
    (hz : 0 ∈ S) (h3 : ¬3 ∣ (S.erase 0).card) : FaceConnected (S.erase 0) := by
  obtain ⟨d,hd,hh⟩ := exists_diagonal (symmetric_erase h) h3
  obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hd
  obtain ⟨e,he,rr⟩ := last_exit (hc.2 0 hz d hm) hn
  have hub (x : Cell) (hx : x ∈ S.erase 0) : Reach (S.erase 0) x d := by
    obtain ⟨hx0,hxm⟩ := Finset.mem_erase.mp hx
    obtain ⟨u,hu,ru⟩ := last_exit (hc.2 0 hz x hxm) hx0
    exact (reach_rev ru).trans (axis_reach (symmetric_erase h) hh he rr u hu)
  exact ⟨⟨d,hd⟩,fun x hx y hy => (hub x hx).trans (reach_rev (hub y hy))⟩

end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334

abbrev Fam (n : ℕ) : Set (Finset Cell) := {S | S.card=n ∧ FaceConnected S ∧ FullySymmetric S}

private theorem between {S : Finset Cell} {p q : Cell} (r : Reach S p q) (hp : p ∈ S)
    (i : Fin 3) (t : ℤ) (hl : p i ≤ t) (hr : t ≤ q i) :
    ∃ w ∈ S, w i = t := by
  induction r with
  | refl => exact ⟨_,hp,by omega⟩
  | @tail u v r h ih =>
    by_cases hu : t ≤ u i
    · exact ih hu
    · obtain ⟨huS,hvS,j,hj,others⟩ := h
      refine ⟨v,hvS,?_⟩
      by_cases he : i=j
      · subst j
        have hb := (abs_le.mp (le_of_eq hj)).1
        omega
      · have := others i he
        omega

private theorem pos_bound {S : Finset Cell} {p : Cell} (h : FullySymmetric S)
    (hc : FaceConnected S) (hp : p ∈ S) (i : Fin 3) (hpos : 0 ≤ p i) :
    p i ≤ (S.card : ℤ) := by
  have inc : Finset.Icc (0 : ℤ) (p i) ⊆ S.image (fun x => x i) := by
    intro t ht
    obtain ⟨t0,t1⟩ := Finset.mem_Icc.mp ht
    obtain ⟨w,hw,hh⟩ := between (hc.2 _ (neg_mem h hp) _ hp) (neg_mem h hp) i t
      (by change -p i ≤ t; omega) t1
    exact Finset.mem_image.mpr ⟨w,hw,hh⟩
  have bound := (Finset.card_le_card inc).trans (Finset.card_image_le (f:=fun x : Cell => x i))
  rw [Int.card_Icc] at bound
  omega

theorem finite_family (n : ℕ) : (Fam n).Finite := by
  classical
  let cube : Finset Cell := Fintype.piFinset (fun _ => Finset.Icc (-(n:ℤ)) (n:ℤ))
  apply cube.powerset.finite_toSet.subset
  rintro S ⟨hN,hc,hs⟩
  apply Finset.mem_powerset.mpr
  intro p hp
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  by_cases hl : 0 ≤ p i
  · have hh := pos_bound hs hc hp i hl
    omega
  · have hh := pos_bound hs hc (neg_mem hs hp) i (by change 0 ≤ -p i; omega)
    change -p i ≤ (S.card:ℤ) at hh
    omega

end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334

def Near : Set (Finset Cell) := {S | ∃ p ∈ S, FaceAdjacent 0 p}

theorem zero_absent {S : Finset Cell} (hs : FullySymmetric S) (he : 2 ∣ S.card) :
    0 ∉ S := by
  intro h0
  have h1 := Finset.card_erase_add_one h0
  have con := zero_mem (symmetric_erase hs) (by omega : ¬2 ∣ (S.erase 0).card)
  simp at con

theorem inserted {S : Finset Cell} (h : FullySymmetric S) (hc : FaceConnected S)
    (hn : S ∈ Near) : FaceConnected (insert 0 S) ∧ FullySymmetric (insert 0 S) := by
  classical
  obtain ⟨e,he,ha⟩ := hn
  have toHub (x : Cell) (hx : x ∈ insert 0 S) : Reach (insert 0 S) x e := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact .single ⟨by simp, Finset.mem_insert_of_mem he,ha⟩
    · exact (hc.2 x hx e he).lift id (fun _ _ hxy =>
        ⟨Finset.mem_insert_of_mem hxy.1,Finset.mem_insert_of_mem hxy.2.1,hxy.2.2⟩)
  refine ⟨⟨⟨e,Finset.mem_insert_of_mem he⟩,fun x hx y hy =>
      (toHub x hx).trans (reach_rev (toHub y hy))⟩,?_⟩
  intro x hx σ s
  rcases Finset.mem_insert.mp hx with rfl | hx
  · apply Finset.mem_insert.mpr
    left
    funext j
    cases s j <;> simp
  · exact Finset.mem_insert_of_mem (h x hx σ s)

theorem erase_bijection (m : ℕ) (even : 2 ∣ m) (nontriple : ¬3 ∣ m) :
    polycubeCount (m+1) = ((Fam m) ∩ Near).ncard := by
  classical
  change (Fam (m+1)).ncard = _
  apply Set.ncard_congr (fun S _ => S.erase 0)
  · rintro S ⟨hN,hc,hs⟩
    have hz := zero_mem hs (by omega : ¬2 ∣ S.card)
    have hn : (S.erase 0).card=m := by rw [Finset.card_erase_of_mem hz,hN]; omega
    have hh := connected_erase hs hc hz (hn.symm ▸ nontriple)
    refine ⟨⟨hn,hh,symmetric_erase hs⟩,?_⟩
    obtain ⟨v,hv⟩ := hh.1
    obtain ⟨hv0,hvS⟩ := Finset.mem_erase.mp hv
    obtain ⟨e,he,rr⟩ := last_exit (hc.2 0 hz v hvS) hv0
    have hem : e ∈ S.erase 0 := by
      rcases rr.cases_head with rfl | ⟨w,hw,-⟩
      · exact hv
      · exact hw.1
    exact ⟨e,hem,he⟩
  · rintro S T ⟨hS,-,hs⟩ ⟨hT,-,ht⟩ h
    have s0 := zero_mem hs (by omega : ¬2 ∣ S.card)
    have t0 := zero_mem ht (by omega : ¬2 ∣ T.card)
    simpa [Finset.insert_erase s0,Finset.insert_erase t0] using congrArg (insert 0) h
  · rintro T ⟨⟨hT,hc,hs⟩,near⟩
    have hz := zero_absent hs (hT.symm ▸ even)
    have ins := inserted hs hc near
    exact ⟨insert 0 T,⟨by simp [Finset.card_insert_of_notMem hz,hT],ins⟩,Finset.erase_insert hz⟩

theorem difference (m : ℕ) (even : 2 ∣ m) (nontriple : ¬3 ∣ m) :
    polycubeCount (m+1) + ((Fam m) \ Near).ncard = polycubeCount m := by
  rw [erase_bijection m even nontriple]
  exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (finite_family m)

theorem odd_classes (n : ℕ) (hn : n%6=3 ∨ n%6=5) :
    polycubeCount n ≤ polycubeCount (n-1) := by
  have e := difference (n-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at e
  omega

end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334
def ray (r : ℕ) (p : Fin 3 × Bool) : Cell :=
  axis p.1 (if p.2 then (r:ℤ) else -(r:ℤ))
def ring (r : ℕ) : Finset Cell := Finset.univ.image (ray r)

def Ready (m r : ℕ) := ∃ S ∈ Fam m, S ∉ Near ∧
    (∀ x ∈ S, ∀ i, |x i| ≤ (r:ℤ)) ∧ ∀ a, ray r a ∈ S

private theorem ray_size (r : ℕ) (hr : 0<r) : (ring r).card=6 := by
  have inj : Function.Injective (ray r) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have h1 := congrFun eq i
    have e : i=j := by
      by_contra he
      cases a <;> cases b <;> simp [ray,axis,he] at h1 <;> omega
    subst j
    cases a <;> cases b <;> simp_all [ray,axis]
  rw [ring,Finset.card_image_of_injective _ inj]
  decide

private theorem ray_bound (r : ℕ) (z : Fin 3 × Bool) (i : Fin 3) :
    |ray r z i| = if i=z.1 then (r:ℤ) else 0 := by
  rcases z with ⟨j,b⟩
  by_cases eq : i=j <;> cases b <;> simp [ray,axis,eq]

private theorem ring_symmetric (r : ℕ) : FullySymmetric (ring r) := by
  intro x hx σ f
  obtain ⟨⟨i,b⟩,-,rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_image.mpr ⟨⟨σ.symm i,if f (σ.symm i) then !b else b⟩,by simp,?_⟩
  funext j
  by_cases eq : j=σ.symm i
  · subst j
    cases hf : f (σ.symm i) <;> cases b <;> simp [ray,axis]
  · have ne : σ j ≠ i := fun hh => eq (σ.injective (by simpa using hh))
    simp [ray,axis,eq,ne]

private theorem ray_adj (r : ℕ) (z : Fin 3 × Bool) : FaceAdjacent (ray (r+1) z) (ray r z) := by
  obtain ⟨i,b⟩ := z
  refine ⟨i,?_,fun j ne => by simp [ray,axis,ne]⟩
  cases b <;> simp [ray,axis]

theorem extend_ray {m r : ℕ} (hr : 1 ≤ r) (H : Ready m r) : Ready (m+6) (r+1) := by
  classical
  obtain ⟨S,⟨sm,sc,sy⟩,no,bnd,axis_mem⟩ := H
  let T := S ∪ ring (r+1)
  have dis : Disjoint S (ring (r+1)) := by
    apply Finset.disjoint_left.mpr
    intro p hp hh
    obtain ⟨z,-,rfl⟩ := Finset.mem_image.mp hh
    have h1 := bnd _ hp z.1
    rw [ray_bound,if_pos rfl] at h1
    omega
  have inc : S ⊆ T := Finset.subset_union_left
  have extra : ring (r+1) ⊆ T := Finset.subset_union_right
  obtain ⟨hub,hubs⟩ := sc.1
  have inside (x) (hx : x ∈ S) : Reach T x hub :=
    (sc.2 x hx hub hubs).lift id (fun _ _ h => ⟨inc h.1,inc h.2.1,h.2.2⟩)
  have con (x) (hx : x ∈ T) : Reach T x hub := by
    rcases Finset.mem_union.mp hx with h|h
    · exact inside _ h
    obtain ⟨z,-,rfl⟩ := Finset.mem_image.mp h
    exact (inside _ (axis_mem z)).head ⟨hx,inc (axis_mem z),ray_adj r z⟩
  refine ⟨T,⟨?_,⟨⟨hub,inc hubs⟩,fun x hx y hy => (con x hx).trans (reach_rev (con y hy))⟩,?_⟩,?_,?_,?_⟩
  · exact (Finset.card_union_of_disjoint dis).trans (by rw [sm,ray_size _ (by omega)])
  · intro x hx σ f
    rcases Finset.mem_union.mp hx with h|h
    · exact inc (sy _ h _ _)
    · exact extra (ring_symmetric _ _ h _ _)
  · rintro ⟨x,hx,ha⟩
    rcases Finset.mem_union.mp hx with h|h
    · exact no ⟨x,h,ha⟩
    obtain ⟨z,-,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,s,hs,he⟩ := adj_axis ha
    have eq := congrArg (fun p : Cell => |p z.1|) he
    change |ray _ z z.1| = |axis j s z.1| at eq
    rw [ray_bound,if_pos rfl] at eq
    rcases hs with rfl|rfl <;> by_cases hq : z.1=j <;> simp [axis,hq] at eq <;> omega
  · intro x hx i
    rcases Finset.mem_union.mp hx with h|h
    · exact (bnd _ h _).trans (by omega)
    obtain ⟨z,-,rfl⟩ := Finset.mem_image.mp h
    rw [ray_bound]
    split <;> omega
  · exact fun z => extra (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩)

theorem extend_all {m r : ℕ} (hr : 1 ≤ r) (H : Ready m r) (k : ℕ) : Ready (m+6*k) (r+k) := by
  induction k with
  | zero => simpa using H
  | succ k ih => simpa [Nat.mul_succ,Nat.add_assoc] using extend_ray (by omega) ih

theorem strict_of_ready {m r : ℕ} (he : 2 ∣ m) (ht : ¬3 ∣ m) (h : Ready m r) :
    polycubeCount (m+1) < polycubeCount m := by
  obtain ⟨S,hs,notnear,-⟩ := h
  have pos : 0 < (Fam m \ Near).ncard := Set.ncard_pos ((finite_family m).sdiff) |>.mpr ⟨S,hs,notnear⟩
  have := difference m he ht
  omega
end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334
def swap01 (p : Cell) : Cell := fun j => p (Equiv.swap 0 1 j)
def swap12 (p : Cell) : Cell := fun j => p (Equiv.swap 1 2 j)
def flip0 (p : Cell) : Cell := fun j => if j=0 then -p j else p j
def closedIn (S : Finset Cell) (f : Cell → Cell) := ∀ p ∈ S, f p ∈ S

theorem symmetry_generators {S : Finset Cell} (h0 : closedIn S swap01)
    (h1 : closedIn S swap12) (h2 : closedIn S flip0) : FullySymmetric S := by
  have rp (p : Cell) (hp : p ∈ S) (σ : Equiv.Perm (Fin 3)) : (fun j => p (σ j)) ∈ S := by
    have hcases : ∀ σ : Equiv.Perm (Fin 3),
        σ=1 ∨ σ=Equiv.swap 0 1 ∨ σ=Equiv.swap 1 2 ∨
        σ=(Equiv.swap 0 1)*(Equiv.swap 1 2) ∨ σ=(Equiv.swap 1 2)*(Equiv.swap 0 1) ∨
        σ=(Equiv.swap 0 1)*(Equiv.swap 1 2)*(Equiv.swap 0 1) := by decide
    rcases hcases σ with eq|eq|eq|eq|eq|eq <;> subst σ
    · exact hp
    · exact h0 _ hp
    · exact h1 _ hp
    · exact h1 _ (h0 _ hp)
    · exact h0 _ (h1 _ hp)
    · exact h0 _ (h1 _ (h0 _ hp))
  let flip (j : Fin 3) (p : Cell) : Cell := fun l => if l=j then -p l else p l
  have fl (j : Fin 3) (p : Cell) (hp : p ∈ S) : flip j p ∈ S := by
    let τ := Equiv.swap 0 j
    have h := rp _ (h2 _ (rp p hp τ)) τ
    have eq : (fun k => flip0 (fun u => p (τ u)) (τ k)) = flip j p := by
      funext k
      simp [τ,flip0,flip,Equiv.swap_apply_eq_iff]
    rwa [eq] at h
  intro p hp σ neg
  let q : Cell := fun i => p (σ i)
  let f (j : Fin 3) (p : Cell) : Cell := if neg j then flip j p else p
  have keeps (j) (x) (hx : x ∈ S) : f j x ∈ S := by
    dsimp [f]; split
    · exact fl _ _ hx
    · exact hx
  have h := keeps 2 _ (keeps 1 _ (keeps 0 q (rp _ hp σ)))
  have eq : f 2 (f 1 (f 0 q)) = fun j => if neg j then -p (σ j) else p (σ j) := by
    funext j
    rcases (show j=0 ∨ j=1 ∨ j=2 by fin_cases j <;> decide) with rfl|rfl|rfl <;> cases e0 : neg 0 <;> cases e1 : neg 1 <;> cases e2 : neg 2 <;> simp +decide [f,flip,q,e0,e1,e2]
  rwa [eq] at h
end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334
def man (p q : Cell) : ℕ :=
  (p 0-q 0).natAbs + (p 1-q 1).natAbs + (p 2-q 2).natAbs
private theorem adjacent_of_man {p q : Cell} (hm : man p q=1) : FaceAdjacent p q := by
  unfold man at hm
  have h0 := Int.natCast_natAbs (p 0-q 0)
  have h1 := Int.natCast_natAbs (p 1-q 1)
  have h2 := Int.natCast_natAbs (p 2-q 2)
  have a : |p 0-q 0|≥0 := abs_nonneg _
  have b : |p 1-q 1|≥0 := abs_nonneg _
  have c : |p 2-q 2|≥0 := abs_nonneg _
  have eq0 (i : Fin 3) (hh : |p i-q i|=0) : p i=q i := sub_eq_zero.mp (abs_eq_zero.mp hh)
  rcases (show |p 0-q 0|=1 ∨ |p 1-q 1|=1 ∨ |p 2-q 2|=1 by omega) with t|t|t
  · refine ⟨0,t,?_⟩;intro j hj;fin_cases j <;> first | exact False.elim (hj rfl) | exact eq0 0 (by omega) | exact eq0 1 (by omega) | exact eq0 2 (by omega)
  · refine ⟨1,t,?_⟩;intro j hj;fin_cases j <;> first | exact False.elim (hj rfl) | exact eq0 0 (by omega) | exact eq0 1 (by omega) | exact eq0 2 (by omega)
  · refine ⟨2,t,?_⟩;intro j hj;fin_cases j <;> first | exact False.elim (hj rfl) | exact eq0 0 (by omega) | exact eq0 1 (by omega)

def checkPath : List Cell → Bool
  | [] => false
  | [_] => true
  | a::b::xs => (b::xs).any (fun q => man a q == 1) && checkPath (b::xs)

private theorem checks_connected (l : List Cell) (h : checkPath l=true) : FaceConnected l.toFinset := by
  induction l with
  | nil => simp [checkPath] at h
  | cons a l ih =>
    cases l with
    | nil =>
      refine ⟨⟨a,by simp⟩,?_⟩
      intro x hx y hy
      have xx : x=a := by simpa using hx
      have yy : y=a := by simpa using hy
      subst x; subst y; exact .refl
    | cons b xs =>
      change (_ && _) = true at h
      obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨q,hq,adj⟩ := List.any_eq_true.mp ha
      let L := b::xs
      have co := ih hc
      have ins : L.toFinset ⊆ (a::L).toFinset := by simp
      have hq' : q ∈ L.toFinset := List.mem_toFinset.mpr hq
      have adjacent := adjacent_of_man (beq_iff_eq.mp adj)
      have all (x) (hx : x ∈ (a::L).toFinset) : Reach (a::L).toFinset x q := by
        rw [List.toFinset_cons] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact .single ⟨by simp,ins hq',adjacent⟩
        · exact (co.2 x hx q hq').lift id (fun _ _ h => ⟨ins h.1,ins h.2.1,h.2.2⟩)
      exact ⟨⟨q,ins hq'⟩,fun x hx y hy => (all x hx).trans (reach_rev (all y hy))⟩

def code (a b c : ℤ) : Cell := ![a,b,c]
def symGood (S : Finset Cell) : Prop := closedIn S swap01 ∧ closedIn S swap12 ∧ closedIn S flip0
instance (S : Finset Cell) : Decidable (symGood S) := by unfold symGood closedIn; infer_instance

def coreCheck (l : List Cell) (m : ℕ) := checkPath l = true ∧ l.toFinset.card=m ∧ symGood l.toFinset ∧
    (∀ p ∈ l, ∀ j, |p j| ≤ (2:ℤ)) ∧ (∀ p ∈ l, man 0 p ≠ 1)
instance (l : List Cell) (m : ℕ) : Decidable (coreCheck l m) := by unfold coreCheck; infer_instance

theorem core_good {l : List Cell} {m} (h : coreCheck l m) : l.toFinset ∈ Fam m ∧
    l.toFinset ∉ Near ∧ ∀ p ∈ l.toFinset, ∀ j, |p j| ≤ (2:ℤ) := by
  obtain ⟨path,card,sym,radius,avoid⟩ := h
  refine ⟨⟨card,checks_connected l path,symmetry_generators sym.1 sym.2.1 sym.2.2⟩,?_,fun p hp => radius p (List.mem_toFinset.mp hp)⟩
  rintro ⟨p,hp,ap⟩
  obtain ⟨i,t,sg,rfl⟩ := adj_axis ap
  apply avoid _ (List.mem_toFinset.mp hp)
  fin_cases i <;> rcases sg with rfl|rfl <;> decide

theorem core_ready {l : List Cell} {m} (h : coreCheck l m)
    (extra : ∀ z, ray 2 z ∈ l.toFinset) : Ready m 2 :=
  let hh := core_good h
  ⟨_,hh.1,hh.2.1,hh.2.2,extra⟩
end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334
private def seed44 : List Cell := [
  code 2 1 0,
  code 1 2 0,
  code 1 1 0,
  code 2 0 1,
  code 1 0 2,
  code 1 1 1,
  code 0 2 1,
  code 0 1 2,
  code 2 0 (-1),
  code 1 0 (-2),
  code 2 (-1) 0,
  code 1 (-2) 0,
  code 1 1 (-1),
  code 0 2 (-1),
  code 0 1 (-2),
  code (-1) 2 0,
  code (-2) 1 0,
  code 1 0 1,
  code 0 1 1,
  code 1 0 (-1),
  code 1 (-1) 0,
  code 0 1 (-1),
  code (-1) 1 0,
  code 1 (-1) 1,
  code 0 (-1) 2,
  code 0 (-2) 1,
  code (-1) 1 1,
  code (-1) 0 2,
  code (-2) 0 1,
  code 1 (-1) (-1),
  code 0 (-1) (-2),
  code 0 (-2) (-1),
  code (-1) 1 (-1),
  code (-1) 0 (-2),
  code (-2) 0 (-1),
  code 0 (-1) 1,
  code (-1) 0 1,
  code 0 (-1) (-1),
  code (-1) 0 (-1),
  code (-1) (-1) 1,
  code (-1) (-1) (-1),
  code (-1) (-2) 0,
  code (-1) (-1) 0,
  code (-2) (-1) 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem certified44 : coreCheck seed44 44 := by decide +kernel
theorem miss44 : (Fam 44 \ Near).Nonempty := ⟨_,(core_good certified44).1,(core_good certified44).2.1⟩
end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334
private def seed50 : List Cell := [
  code 2 1 0,
  code 2 0 0,
  code 1 1 0,
  code 2 0 1,
  code 2 0 (-1),
  code 2 (-1) 0,
  code 1 2 0,
  code 1 1 1,
  code 0 2 1,
  code 1 0 2,
  code 0 1 2,
  code 1 1 (-1),
  code 0 2 (-1),
  code 1 0 (-2),
  code 0 1 (-2),
  code 1 0 1,
  code 1 0 (-1),
  code 1 (-1) 0,
  code 0 2 0,
  code 0 1 1,
  code 0 0 2,
  code 0 1 (-1),
  code 0 0 (-2),
  code 1 (-1) 1,
  code 0 (-1) 2,
  code 1 (-1) (-1),
  code 0 (-1) (-2),
  code 1 (-2) 0,
  code 0 (-2) 1,
  code 0 (-2) (-1),
  code (-1) 2 0,
  code (-1) 1 1,
  code (-1) 0 2,
  code (-1) 1 (-1),
  code (-1) 0 (-2),
  code 0 (-1) 1,
  code 0 (-1) (-1),
  code 0 (-2) 0,
  code (-1) 1 0,
  code (-1) 0 1,
  code (-1) 0 (-1),
  code (-1) (-1) 1,
  code (-1) (-1) (-1),
  code (-1) (-2) 0,
  code (-2) 1 0,
  code (-2) 0 1,
  code (-2) 0 (-1),
  code (-1) (-1) 0,
  code (-2) 0 0,
  code (-2) (-1) 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem certified50 : coreCheck seed50 50 := by decide +kernel
theorem ready50 : Ready 50 2 :=
  core_ready certified50 (by decide +kernel)
end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334
private def seed88 : List Cell := [
  code 2 2 2,
  code 2 2 1,
  code 2 1 2,
  code 1 2 2,
  code 2 2 0,
  code 2 1 1,
  code 1 2 1,
  code 1 1 2,
  code 2 0 2,
  code 0 2 2,
  code 2 2 (-1),
  code 1 1 1,
  code 2 (-1) 2,
  code (-1) 2 2,
  code 2 2 (-2),
  code 2 1 (-1),
  code 1 2 (-1),
  code 1 1 0,
  code 1 1 (-2),
  code 2 (-1) 1,
  code 1 0 1,
  code 0 1 1,
  code (-1) 2 1,
  code 2 (-2) 2,
  code 1 (-1) 2,
  code 1 (-2) 1,
  code (-1) 1 2,
  code (-2) 2 2,
  code (-2) 1 1,
  code 2 1 (-2),
  code 2 (-2) 1,
  code 1 2 (-2),
  code (-2) 2 1,
  code 1 1 (-1),
  code 1 (-1) 1,
  code (-1) 1 1,
  code 1 (-2) 2,
  code (-2) 1 2,
  code 2 0 (-2),
  code 2 (-2) 0,
  code 0 2 (-2),
  code (-2) 2 0,
  code 2 (-1) (-1),
  code 1 0 (-1),
  code 1 (-1) 0,
  code 0 1 (-1),
  code (-1) 2 (-1),
  code (-1) 1 0,
  code 0 (-1) 1,
  code (-1) 0 1,
  code 0 (-2) 2,
  code (-1) (-1) 2,
  code (-2) 0 2,
  code 2 (-1) (-2),
  code 2 (-2) (-1),
  code (-1) 2 (-2),
  code (-2) 2 (-1),
  code 1 (-1) (-1),
  code (-1) 1 (-1),
  code (-1) (-1) 1,
  code (-1) (-2) 2,
  code (-2) (-1) 2,
  code 2 (-2) (-2),
  code 1 (-1) (-2),
  code 1 (-2) (-1),
  code (-1) 1 (-2),
  code (-2) 2 (-2),
  code (-2) 1 (-1),
  code 0 (-1) (-1),
  code (-1) 0 (-1),
  code (-1) (-1) 0,
  code (-1) (-2) 1,
  code (-2) (-1) 1,
  code (-2) (-2) 2,
  code 1 (-2) (-2),
  code (-2) 1 (-2),
  code (-1) (-1) (-1),
  code (-2) (-2) 1,
  code 0 (-2) (-2),
  code (-1) (-1) (-2),
  code (-2) 0 (-2),
  code (-1) (-2) (-1),
  code (-2) (-1) (-1),
  code (-2) (-2) 0,
  code (-1) (-2) (-2),
  code (-2) (-1) (-2),
  code (-2) (-2) (-1),
  code (-2) (-2) (-2)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem certified88 : coreCheck seed88 88 := by decide +kernel
theorem miss88 : (Fam 88 \ Near).Nonempty := ⟨_,(core_good certified88).1,(core_good certified88).2.1⟩
end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334
private def seed94 : List Cell := [
  code 2 2 2,
  code 2 2 1,
  code 2 1 2,
  code 1 2 2,
  code 1 1 1,
  code 2 1 1,
  code 1 2 1,
  code 1 1 2,
  code 2 1 0,
  code 2 0 1,
  code 2 2 (-1),
  code 1 2 0,
  code 0 2 1,
  code 2 (-1) 2,
  code 1 0 2,
  code 0 1 2,
  code (-1) 2 2,
  code 2 2 (-2),
  code 2 1 (-1),
  code 2 0 0,
  code 2 (-1) 1,
  code 2 (-2) 2,
  code 1 2 (-1),
  code 0 2 0,
  code (-1) 2 1,
  code (-2) 2 2,
  code 1 (-1) 2,
  code 0 0 2,
  code (-1) 1 2,
  code 2 1 (-2),
  code 1 2 (-2),
  code 1 1 (-1),
  code 2 0 (-1),
  code 2 (-1) 0,
  code 2 (-2) 1,
  code 1 (-1) 1,
  code 1 (-2) 2,
  code 0 2 (-1),
  code (-1) 2 0,
  code (-1) 1 1,
  code (-2) 2 1,
  code (-2) 1 2,
  code 0 (-1) 2,
  code (-1) 0 2,
  code 1 1 (-2),
  code 2 (-1) (-1),
  code 2 (-2) (-2),
  code 1 (-2) 1,
  code (-1) 2 (-1),
  code (-2) 2 (-2),
  code (-2) 1 1,
  code (-1) (-1) 2,
  code (-2) (-2) 2,
  code 2 (-1) (-2),
  code 1 0 (-2),
  code 0 1 (-2),
  code (-1) 2 (-2),
  code 2 (-2) (-1),
  code 1 (-1) (-1),
  code 1 (-2) (-2),
  code 1 (-2) 0,
  code 0 (-2) 1,
  code (-1) (-2) 2,
  code (-1) 1 (-1),
  code (-2) 2 (-1),
  code (-2) 1 (-2),
  code (-2) 1 0,
  code (-1) (-1) 1,
  code (-2) 0 1,
  code (-2) (-1) 2,
  code (-2) (-2) 1,
  code 1 (-1) (-2),
  code 0 0 (-2),
  code (-1) 1 (-2),
  code 1 (-2) (-1),
  code 0 (-2) 0,
  code (-1) (-2) 1,
  code (-2) 1 (-1),
  code (-2) 0 0,
  code (-2) (-1) 1,
  code 0 (-1) (-2),
  code (-1) 0 (-2),
  code 0 (-2) (-1),
  code (-1) (-2) 0,
  code (-1) (-1) (-1),
  code (-2) 0 (-1),
  code (-2) (-1) 0,
  code (-1) (-1) (-2),
  code (-1) (-2) (-1),
  code (-2) (-1) (-1),
  code (-1) (-2) (-2),
  code (-2) (-1) (-2),
  code (-2) (-2) (-1),
  code (-2) (-2) (-2)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem certified94 : coreCheck seed94 94 := by decide +kernel
theorem ready94 : Ready 94 2 :=
  core_ready certified94 (by decide +kernel)
end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334

private theorem strict_miss {m : ℕ} (he : 2 ∣ m) (ht : ¬3 ∣ m) (h : (Fam m \ Near).Nonempty) :
    polycubeCount (m+1) < polycubeCount m := by
  have pos := (Set.ncard_pos ((finite_family m).sdiff) (s:=Fam m \ Near)).mpr h
  have := difference m he ht
  omega

/-- Strict comparisons in the two odd residue classes, beginning at their
actual eventual strictness thresholds. -/
theorem strict_classes (m : ℕ) (h : (m % 6 = 2 ∧ 44 ≤ m) ∨ (m % 6 = 4 ∧ 88 ≤ m)) :
    polycubeCount (m+1) < polycubeCount m := by
  rcases h with ⟨h,hlo⟩|⟨h,hlo⟩
  · by_cases h44 : m=44
    · subst m
      exact strict_miss (by decide) (by decide) miss44
    let k := (m-50)/6
    have e : m=50+6*k := by dsimp [k]; omega
    exact strict_of_ready (by omega) (by omega) (e.symm ▸ extend_all (by decide) ready50 k)
  · by_cases h88 : m=88
    · subst m
      exact strict_miss (by decide) (by decide) miss88
    let k := (m-94)/6
    have e : m=94+6*k := by dsimp [k]; omega
    exact strict_of_ready (by omega) (by omega) (e.symm ▸ extend_all (by decide) ready94 k)
end CellPolycube
