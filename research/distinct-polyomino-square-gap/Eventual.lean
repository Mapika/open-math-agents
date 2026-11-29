import OMAStatements.S_oeis_a144876

/-!
# The distinct-polyomino area bound fails on every sufficiently large square

Neder's 2019 conjecture in A144876 concerns all free polyominoes. Each of two
explicit connected shapes encloses two unit holes. A dissection containing
either would have two congruent monomino pieces. On a sufficiently large
board one or two of the largest pieces can be exchanged for missing types
and a bar, increasing the unrestricted count at the same total area.
-/

namespace Neder
open OMA.S_oeis_a144876

theorem congr_card {a b : Shape} (h : congruent a b) : a.card=b.card := by
  obtain ⟨swap,sx,sy,off,hx,hy,rfl⟩ := h
  rw [Finset.card_image_of_injective]
  cases swap <;> rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    intro ⟨a,b⟩ ⟨c,d⟩ eq <;> simp at eq <;> simp [eq.1,eq.2]

def bar (k : ℕ) : Shape := (Finset.range k).image (fun j : ℕ => (((j:ℤ),0):Cell))

theorem bar_card (k : ℕ) : (bar k).card=k := by
  rw [bar,Finset.card_image_of_injective,Finset.card_range]
  intro a b h
  have eq : (a:ℤ)=(b:ℤ) := congrArg Prod.fst h
  exact_mod_cast eq

private def onBar {k : ℕ} (i : Fin k) : {c // c∈bar k} :=
  ⟨((i.val:ℤ),0),Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩⟩

private theorem barPath {k : ℕ} (i j : Fin k) (h : i.val≤j.val) :
    Relation.ReflTransGen (fun a b : {c // c∈bar k} => adjacent a.val b.val) (onBar i) (onBar j) := by
  generalize hj : j.val = n
  revert j
  induction n with
  | zero =>
    intro j h hj
    have : i=j := Fin.ext (by omega)
    subst j; rfl
  | succ n ih =>
    intro j h hj
    by_cases e : i=j
    · subst j; rfl
    have hn : n<k := by have := j.isLt; omega
    let q : Fin k := ⟨n,hn⟩
    have p := ih q (by change i.val≤n; have he : i.val≠j.val := fun eq => e (Fin.ext eq); omega) rfl
    exact p.tail (Or.inr ⟨rfl,Or.inl (by change (n:ℤ)+1=(j.val:ℤ);exact_mod_cast hj.symm)⟩)

theorem bar_poly {k : ℕ} (hk : 0<k) : polyomino (bar k) := by
  let z : Fin k := ⟨0,hk⟩
  refine ⟨⟨_,(onBar z).property⟩,?_⟩
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  let u : Fin k := ⟨i,Finset.mem_range.mp hi⟩
  let v : Fin k := ⟨j,Finset.mem_range.mp hj⟩
  change Relation.ReflTransGen _ (onBar u) (onBar v)
  rcases le_total i j with h|h
  · exact barPath u v h
  · let : Std.Symm (fun a b : {c // c∈bar k} => adjacent a.val b.val) := ⟨by
      intro a b h
      rcases h with ⟨hx,hs⟩ | ⟨hy,hs⟩
      · exact Or.inl ⟨hx.symm,hs.symm⟩
      · exact Or.inr ⟨hy.symm,hs.symm⟩⟩
    exact Std.Symm.symm _ _ (barPath v u h)

end Neder

namespace Neder
open OMA.S_oeis_a144876

private def cellGraph (s : Shape) : SimpleGraph (↥s) where
  Adj a b := adjacent a.val b.val
  symm := ⟨by intro a b h; unfold adjacent at *; omega⟩
  loopless := ⟨by intro a h; unfold adjacent at h; omega⟩

private theorem cell_bounds {s : Shape} {u v : ↥s} (w : (cellGraph s).Walk u v) :
    -(w.length : ℤ) ≤ v.val.1-u.val.1 ∧ v.val.1-u.val.1 ≤ w.length ∧
    -(w.length : ℤ) ≤ v.val.2-u.val.2 ∧ v.val.2-u.val.2 ≤ w.length := by
  induction w with
  | nil => simp
  | cons h p ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have he : adjacent _ _ := h
    unfold adjacent at he
    omega

private noncomputable def origin (s : Shape) : Cell :=
  if hs : s.Nonempty then hs.choose else (0,0)

private noncomputable def normalized (s : Shape) : Shape :=
  s.image (fun c => (c.1-(origin s).1,c.2-(origin s).2))

private noncomputable def box (B : ℕ) : Finset Cell :=
  (Finset.Icc (-(B : ℤ)) (B : ℤ)).product (Finset.Icc (-(B : ℤ)) (B : ℤ))

private theorem normalized_sub {B : ℕ} {s : Shape} (hs : polyomino s) (hB : s.card ≤ B) :
    normalized s ⊆ box B := by
  classical
  rintro c hc
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
  have ho : origin s ∈ s := by simp only [origin, dif_pos hs.1]; exact hs.1.choose_spec
  let u : ↥s := ⟨origin s,ho⟩
  let v : ↥s := ⟨x,hx⟩
  obtain ⟨p⟩ := (SimpleGraph.reachable_iff_reflTransGen (G:=cellGraph s) u v).2 (hs.2 u v)
  have hp := p.toPath.property.length_lt
  rw [Fintype.card_coe] at hp
  have hw := cell_bounds p.toPath.val
  apply Finset.mem_product.mpr
  simp only [Finset.mem_Icc]
  change -(p.toPath.val.length : ℤ) ≤ x.1-(origin s).1 ∧
    x.1-(origin s).1 ≤ p.toPath.val.length ∧ -(p.toPath.val.length : ℤ) ≤ x.2-(origin s).2 ∧
    x.2-(origin s).2 ≤ p.toPath.val.length at hw
  omega

private theorem equal_normalized {s t : Shape} (h : normalized s = normalized t) : congruent s t := by
  refine ⟨false,1,1,((origin t).1-(origin s).1,(origin t).2-(origin s).2), Or.inl rfl, Or.inl rfl,?_⟩
  ext c
  simp only [Bool.false_eq_true, if_false, one_mul, Finset.mem_image]
  constructor
  · intro hc
    have ht := Finset.mem_image_of_mem (fun c : Cell => (c.1-(origin t).1,c.2-(origin t).2)) hc
    change _ ∈ normalized t at ht
    rw [← h] at ht
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp ht
    refine ⟨v,hv,Prod.ext ?_ ?_⟩
    · have := congrArg Prod.fst he; dsimp at *; omega
    · have := congrArg Prod.snd he; dsimp at *; omega
  · rintro ⟨v,hv,rfl⟩
    have ht := Finset.mem_image_of_mem (fun c : Cell => (c.1-(origin s).1,c.2-(origin s).2)) hv
    change _ ∈ normalized s at ht
    rw [h] at ht
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp ht
    convert hw using 1
    congr 1
    · have := congrArg Prod.fst he; dsimp at *; omega
    · have := congrArg Prod.snd he; dsimp at *; omega

private theorem square_size (n : ℕ) : (square n).card = n*n := by
  unfold square
  rw [Finset.card_image_of_injective]
  · simp
  · intro p q h
    apply Prod.ext
    · have := congrArg Prod.fst h; dsimp at this; exact_mod_cast this
    · have := congrArg Prod.snd h; dsimp at this; exact_mod_cast this

theorem eventual_large_tile (B : ℕ) : ∃ bound, ∀ n > bound, ∀ T : Finset Shape,
    distinctPolyominoes T → dissects n T → ∃ p ∈ T, B < p.card := by
  classical
  let C := (box B).powerset
  refine ⟨C.card * B, ?_⟩
  intro n hn T hd ht
  by_contra! small
  have hc : T.card ≤ C.card := Finset.card_le_card_of_injOn normalized
    (fun s hs => Finset.mem_powerset.mpr (normalized_sub (hd.1 s hs) (small s hs)))
    (fun s hs t ht h => hd.2 s hs t ht (equal_normalized h))
  have hu := Finset.card_biUnion_le (s:=T) (t:=id)
  rw [ht.1, square_size] at hu
  have hs := Finset.sum_le_sum (g:=fun _ : Shape => B) small
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  change n*n ≤ ∑ a ∈ T, a.card at hu
  have := (hu.trans hs).trans (Nat.mul_le_mul_right B hc)
  have hpos : 1≤n := by omega
  nlinarith [Nat.mul_le_mul_left n hpos]

theorem large_tile (B : ℕ) : ∃ n : ℕ, 0 < n ∧ ∀ T : Finset Shape,
    distinctPolyominoes T → dissects n T → ∃ p ∈ T, B < p.card := by
  obtain ⟨b,hb⟩ := eventual_large_tile B
  exact ⟨b+1,by omega,hb _ (by omega)⟩

end Neder

namespace Neder
open OMA.S_oeis_a144876
def badA : Shape :=
  {(1,2), (0,2), (0,1), (0,0), (1,0), (2,0), (2,1),
   (2,2), (3,2), (4,2), (4,1), (4,0), (3,0)}
def badB : Shape := insert (3,-1) badA

theorem badA_card : badA.card = 13 := by decide
theorem badB_card : badB.card = 14 := by decide

private theorem adj_rev {x y : Cell} (h : adjacent x y) : adjacent y x := by
  unfold adjacent at *; omega

private theorem poly_grow {s : Shape} {x y : Cell} (hy : y ∈ s) (hxy : adjacent x y)
    (hs : polyomino s) : polyomino (insert x s) := by
  refine ⟨Finset.insert_nonempty _ _, ?_⟩
  let f (c : {c // c ∈ s}) : {c // c ∈ insert x s} :=
    ⟨c.val, Finset.mem_insert_of_mem c.property⟩
  let v : {c // c ∈ s} := ⟨y,hy⟩
  have reach (a : {c // c ∈ insert x s}) :
      Relation.ReflTransGen (fun u w : {c // c ∈ insert x s} => adjacent u.val w.val) a (f v) := by
    rcases Finset.mem_insert.mp a.property with ha | ha
    · apply Relation.ReflTransGen.single
      simpa [f,v,ha] using hxy
    · exact (hs.2 ⟨a.val,ha⟩ v).lift (r := fun u w : {c // c ∈ s} => adjacent u.val w.val) (p := fun u w : {c // c ∈ insert x s} => adjacent u.val w.val) f (fun _ _ h => h)
  have back (a : {c // c ∈ insert x s}) :
      Relation.ReflTransGen (fun u w : {c // c ∈ insert x s} => adjacent u.val w.val) (f v) a := by
    rcases Finset.mem_insert.mp a.property with ha | ha
    · apply Relation.ReflTransGen.single
      simpa [f,v,ha] using adj_rev hxy
    · exact (hs.2 v ⟨a.val,ha⟩).lift (r := fun u w : {c // c ∈ s} => adjacent u.val w.val) (p := fun u w : {c // c ∈ insert x s} => adjacent u.val w.val) f (fun _ _ h => h)
  exact fun a b => (reach a).trans (back b)

theorem badA_poly : polyomino badA := by
  unfold badA
  repeat' first | apply poly_grow (y := _) (Finset.mem_insert_self ..) (by unfold adjacent; decide)
  apply poly_grow (y := (3,0)) (Finset.mem_singleton_self _) (by unfold adjacent; decide)
  refine ⟨Finset.singleton_nonempty _,fun a b => ?_⟩
  have h : a = b := Subtype.ext ((Finset.mem_singleton.mp a.property).trans
      (Finset.mem_singleton.mp b.property).symm)
  subst b; exact .refl

theorem badB_poly : polyomino badB :=
  poly_grow (y := (3,0)) (by decide) (by unfold adjacent; decide) badA_poly

private def motion (w : Bool) (i j : ℤ) (o c : Cell) : Cell :=
  let u := if w then (c.2,c.1) else c
  (o.1+i*u.1, o.2+j*u.2)

private def inverse (w : Bool) (i j : ℤ) (o c : Cell) : Cell :=
  if w then (j*(c.2-o.2),i*(c.1-o.1)) else (i*(c.1-o.1),j*(c.2-o.2))

private theorem undo {w : Bool} {i j : ℤ} (hi : i=1 ∨ i= -1) (hj : j=1 ∨ j= -1)
    (o c : Cell) : inverse w i j o (motion w i j o c) = c := by
  rcases c with ⟨a,b⟩
  cases w <;> rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [inverse,motion]

private theorem redo {w : Bool} {i j : ℤ} (hi : i=1 ∨ i= -1) (hj : j=1 ∨ j= -1)
    (o c : Cell) : motion w i j o (inverse w i j o c) = c := by
  rcases c with ⟨a,b⟩
  cases w <;> rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [inverse,motion]

theorem congruent_symm {a b : Shape} (h : congruent a b) : congruent b a := by
  obtain ⟨w,i,j,o,hi,hj,rfl⟩ := h
  refine ⟨w,if w then j else i,if w then i else j,inverse w i j o (0,0),?_,?_,?_⟩
  · cases w <;> simp_all
  · cases w <;> simp_all
  rw [Finset.image_image]
  convert (Finset.image_id (s:=a)).symm using 2
  funext c
  cases c; cases w <;> rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    simp [inverse]

private def Hole (a : Shape) (x : Cell) : Prop :=
  x ∉ a ∧ ∀ y, adjacent x y → y ∈ a

private theorem hole_move {a : Shape} {x : Cell} (hx : Hole a x) {w : Bool} {i j : ℤ}
    (hi : i=1 ∨ i= -1) (hj : j=1 ∨ j= -1) (o : Cell) :
    Hole (a.image (motion w i j o)) (motion w i j o x) := by
  refine ⟨?_, fun y hy => ?_⟩
  · intro h
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h
    have t := congrArg (inverse w i j o) he
    rw [undo hi hj,undo hi hj] at t
    exact hx.1 (t ▸ hv)
  · refine Finset.mem_image.mpr ⟨inverse w i j o y,hx.2 _ ?_,redo hi hj _ _⟩
    cases w <;> rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp [adjacent,motion,inverse] at * <;> omega

private theorem holeA1 : Hole badA (1,1) := by
  refine ⟨by decide,fun y h => ?_⟩
  have hh : y = (0,1) ∨ y = (2,1) ∨ y = (1,0) ∨ y = (1,2) := by
    rcases y with ⟨a,b⟩
    simp [adjacent,Prod.mk.injEq] at *
    omega
  rcases hh with rfl|rfl|rfl|rfl <;> decide

private theorem holeA2 : Hole badA (3,1) := by
  refine ⟨by decide,fun y h => ?_⟩
  have hh : y = (2,1) ∨ y = (4,1) ∨ y = (3,0) ∨ y = (3,2) := by
    rcases y with ⟨a,b⟩
    simp [adjacent,Prod.mk.injEq] at *
    omega
  rcases hh with rfl|rfl|rfl|rfl <;> decide

private theorem holeB1 : Hole badB (1,1) := ⟨by decide,
  fun a h => Finset.mem_insert_of_mem (holeA1.2 a h)⟩
private theorem holeB2 : Hole badB (3,1) := ⟨by decide,
  fun a h => Finset.mem_insert_of_mem (holeA2.2 a h)⟩

private theorem board_mem {n : ℕ} {x : Cell} : x ∈ square n ↔
    0 ≤ x.1 ∧ x.1 < (n:ℤ) ∧ 0 ≤ x.2 ∧ x.2 < (n:ℤ) := by
  unfold square
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    have hA : a < n := Finset.mem_range.mp ha
    have hB : b < n := Finset.mem_range.mp hb
    dsimp
    omega
  · rintro ⟨hx,hx',hy,hy'⟩
    refine Finset.mem_image.mpr ⟨(x.1.toNat,x.2.toNat),?_,?_⟩
    · apply Finset.mem_product.mpr
      exact ⟨Finset.mem_range.mpr (by dsimp; omega),Finset.mem_range.mpr (by dsimp; omega)⟩
    · exact Prod.ext (Int.toNat_of_nonneg hx) (Int.toNat_of_nonneg hy)

private theorem singleton_at {s : Shape} {x : Cell} (hx : x ∈ s) (hp : polyomino s)
    (h : ∀ y ∈ s, ¬ adjacent x y) : s = {x} := by
  ext y
  rw [Finset.mem_singleton]
  constructor
  · intro hy
    have path := hp.2 ⟨x,hx⟩ ⟨y,hy⟩
    have trapped (v : {c // c ∈ s})
        (r : Relation.ReflTransGen (fun u w : {c // c ∈ s} => adjacent u.val w.val) ⟨x,hx⟩ v) :
        v.val = x := by
      induction r with
      | refl => rfl
      | @tail a b _ hab ih =>
        rw [ih] at hab
        exact False.elim (h b.val b.property hab)
    exact trapped _ path
  · rintro rfl; exact hx

private theorem hole_piece {n : ℕ} {T : Finset Shape} (ht : distinctPolyominoes T)
    (hd : dissects n T) {s : Shape} (hs : s ∈ T) {x : Cell} (h : Hole s x) : {x} ∈ T := by
  have ss : s ⊆ square n := by
    intro v hv
    rw [←hd.1]
    exact Finset.mem_biUnion.mpr ⟨s,hs,hv⟩
  have h1 := board_mem.mp (ss (h.2 (x.1-1,x.2) (by simp [adjacent])))
  have h2 := board_mem.mp (ss (h.2 (x.1+1,x.2) (by simp [adjacent])))
  have hx : x ∈ square n := board_mem.mpr (by dsimp at h1 h2; omega)
  rw [←hd.1] at hx
  obtain ⟨v,hv,hxv⟩ := Finset.mem_biUnion.mp hx
  have hn : s ≠ v := by rintro rfl; exact h.1 hxv
  have he := singleton_at hxv (ht.1 v hv) (by
    intro y hy ha
    exact Finset.disjoint_left.mp (hd.2 s hs v hv hn) (h.2 _ ha) hy)
  exact he ▸ hv

private theorem mono_congr (a b : Cell) : congruent {a} {b} := by
  refine ⟨false,1,1,(b.1-a.1,b.2-a.2),Or.inl rfl,Or.inl rfl,?_⟩
  simp

private theorem two_holes {n : ℕ} {T : Finset Shape} (ht : distinctPolyominoes T)
    (hd : dissects n T) {a : Shape} {x y : Cell} (hx : Hole a x) (hy : Hole a y)
    (hne : x ≠ y) : ∀ p ∈ T, ¬congruent a p := by
  rintro _ hp ⟨w,i,j,o,hi,hj,rfl⟩
  have m1 := hole_piece ht hd hp (hole_move hx hi hj o)
  have m2 := hole_piece ht hd hp (hole_move hy hi hj o)
  have he := ht.2 _ m1 _ m2 (mono_congr _ _)
  have eq := Finset.singleton_inj.mp he
  have t := congrArg (inverse w i j o) eq
  rw [undo hi hj,undo hi hj] at t
  exact hne t

theorem badA_missing {n : ℕ} {T : Finset Shape} (h : distinctPolyominoes T) (d : dissects n T) :
    ∀ p ∈ T, ¬congruent badA p := two_holes h d holeA1 holeA2 (by decide)

theorem badB_missing {n : ℕ} {T : Finset Shape} (h : distinctPolyominoes T) (d : dissects n T) :
    ∀ p ∈ T, ¬congruent badB p := two_holes h d holeB1 holeB2 (by decide)

theorem badA_missing_rev {n : ℕ} {T : Finset Shape} (h : distinctPolyominoes T) (d : dissects n T) :
    ∀ p ∈ T, ¬congruent p badA := fun p hp e => badA_missing h d p hp (congruent_symm e)

theorem badB_missing_rev {n : ℕ} {T : Finset Shape} (h : distinctPolyominoes T) (d : dissects n T) :
    ∀ p ∈ T, ¬congruent p badB := fun p hp e => badB_missing h d p hp (congruent_symm e)

end Neder

namespace Neder
open OMA.S_oeis_a144876
open Finset

theorem piece_area {n : ℕ} {T : Finset Shape} (ht : dissects n T) :
    ∑ a ∈ T, a.card = n^2 := by
  have dh : (T:Set Shape).PairwiseDisjoint id := ht.2
  change (∑ a ∈ T,(id a).card) = _
  rw [←Finset.card_biUnion (t:=id) dh,ht.1]
  unfold square
  rw [Finset.card_image_of_injective]
  · simp [pow_two]
  · intro p q eq
    apply Prod.ext
    · have h : (p.1:ℤ)=(q.1:ℤ) := congrArg Prod.fst eq;exact_mod_cast h
    · have h : (p.2:ℤ)=(q.2:ℤ) := congrArg Prod.snd eq;exact_mod_cast h

private theorem subset_distinct {T S : Finset Shape} (d : distinctPolyominoes T) (sub : S⊆T) :
    distinctPolyominoes S :=
  ⟨fun p hp => d.1 p (sub hp),fun p hp q hq => d.2 p (sub hp) q (sub hq)⟩

private theorem cong_refl (p : Shape) : congruent p p := by
  refine ⟨false,1,1,(0,0),Or.inl rfl,Or.inl rfl,?_⟩
  simp

private theorem add_piece {S : Finset Shape} {p : Shape} (ds : distinctPolyominoes S) (hp : polyomino p)
    (fresh : ∀ q∈S, ¬congruent p q ∧ ¬congruent q p) :
    distinctPolyominoes (insert p S) ∧ p∉S := by
  refine ⟨⟨?_,?_⟩,fun hm => (fresh p hm).1 (cong_refl p)⟩
  · intro a ha;rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hp
    · exact ds.1 a ha
  · intro a ha b hb eq
    rcases Finset.mem_insert.mp ha with ha|ha
    · subst a
      rcases Finset.mem_insert.mp hb with hb|hb
      · exact hb.symm
      · exact ((fresh b hb).1 eq).elim
    · rcases Finset.mem_insert.mp hb with hb|hb
      · subst b;exact ((fresh a ha).2 eq).elim
      · exact ds.2 a ha b hb eq

private theorem by_size {p q : Shape} (h : p.card≠q.card) : ¬congruent p q ∧ ¬congruent q p :=
  ⟨fun eq=>h (congr_card eq),fun eq=>h (congr_card eq).symm⟩

/-- Exchange two forbidden types for larger total cardinality at fixed area. -/
theorem improve {T : Finset Shape} (dt : distinctPolyominoes T) {f g : Shape}
    (pf : polyomino f) (pg : polyomino g) (cf : f.card=13) (cg : g.card=14)
    (af : ∀ q∈T, ¬congruent f q ∧ ¬congruent q f)
    (ag : ∀ q∈T, ¬congruent g q ∧ ¬congruent q g)
    (big : ∃ p ∈ T, 55<p.card) :
    ∃ C : Finset Shape, distinctPolyominoes C ∧ (∑ a ∈ C, a.card) = ∑ a ∈ T, a.card ∧ T.card<C.card := by
  classical
  obtain ⟨large,ml,hl⟩ := big
  obtain ⟨x,hx,hmax⟩ := T.exists_max_image Finset.card ⟨large,ml⟩
  have bigx := hmax large ml
  let S := T.erase x
  have sub : S⊆T := erase_subset _ _
  have ds := subset_distinct dt sub
  have ex := T.sum_erase_add Finset.card hx
  change (∑ a ∈ S, a.card)+x.card=∑ a ∈ T,a.card at ex
  have cx : S.card+1=T.card := by
    dsimp [S];rw [card_erase_of_mem hx]; have := card_pos.mpr ⟨x,hx⟩;omega
  by_cases many : ∃ y∈S,27<y.card
  · obtain ⟨y,hy,hbig⟩ := many
    let R := S.erase y
    have rs : R⊆S := erase_subset _ _
    have dt' := subset_distinct ds rs
    obtain ⟨d1,n1⟩ := add_piece dt' pf (fun q h => af q (sub (rs h)))
    obtain ⟨d2,n2⟩ := add_piece d1 pg (by
      intro q h; rcases mem_insert.mp h with rfl|h
      · exact by_size (by omega)
      · exact ag _ (sub (rs h)))
    let k := x.card+y.card-27
    have bk : x.card<k := by dsimp [k];omega
    have ck := bar_card k
    obtain ⟨d3,n3⟩ := add_piece d2 (bar_poly (k:=k) (by omega)) (by
      intro q h;apply by_size
      rcases mem_insert.mp h with rfl|h
      · omega
      rcases mem_insert.mp h with rfl|h
      · omega
      have := hmax q (sub (rs h));omega)
    refine ⟨_,d3,?_,?_⟩
    · simp only [Finset.sum_insert n3,Finset.sum_insert n2,Finset.sum_insert n1]
      have ey := S.sum_erase_add Finset.card hy
      change (∑ a ∈ R,a.card)+y.card=∑ a ∈ S,a.card at ey
      rw [ck]
      dsimp [k];omega
    · simp only [Finset.card_insert_of_notMem n3,Finset.card_insert_of_notMem n2,Finset.card_insert_of_notMem n1]
      have cy : R.card+1=S.card := by
        dsimp [R];rw [card_erase_of_mem hy]; have := card_pos.mpr ⟨y,hy⟩;omega
      omega
  · obtain ⟨d1,n1⟩ := add_piece ds pf (fun q h => af q (sub h))
    let k := x.card-13
    have bk : 27<k := by dsimp [k];omega
    have ck := bar_card k
    obtain ⟨d2,n2⟩ := add_piece d1 (bar_poly (k:=k) (by omega)) (by
      intro q h;apply by_size
      rcases mem_insert.mp h with rfl|h
      · omega
      · have small : q.card≤27 := by by_contra! hq;exact many ⟨q,h,hq⟩
        omega)
    refine ⟨_,d2,?_,?_⟩
    · simp only [Finset.sum_insert n2,Finset.sum_insert n1]
      rw [ck]
      dsimp [k];omega
    · simp only [Finset.card_insert_of_notMem n2,Finset.card_insert_of_notMem n1];omega

end Neder

namespace Neder
open OMA.S_oeis_a144876

/-- Every sufficiently large square admits an abstract competitor with more shapes
than each actual dissection into pairwise noncongruent free polyominoes. -/
theorem eventually_improvable : ∃ N : ℕ, ∀ n>N, ∀ T : Finset Shape,
    distinctPolyominoes T → dissects n T →
    ∃ C : Finset Shape, distinctPolyominoes C ∧ (∑ a ∈ C, a.card)=n^2 ∧ T.card<C.card := by
  obtain ⟨N,h⟩ := eventual_large_tile 55
  refine ⟨N,?_⟩
  intro n hn T hd ht
  obtain ⟨C,dc,eq,lt⟩ := improve hd badA_poly badB_poly badA_card badB_card
    (fun q hq=>⟨badA_missing hd ht q hq,badA_missing_rev hd ht q hq⟩)
    (fun q hq=>⟨badB_missing hd ht q hq,badB_missing_rev hd ht q hq⟩) (h n hn T hd ht)
  exact ⟨C,dc,eq.trans (piece_area ht),lt⟩

end Neder

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a144876.main) := by
  intro purported
  obtain ⟨N,h⟩ := Neder.eventually_improvable
  obtain ⟨T,hd,ht,largest⟩ := purported (N+1) (by omega)
  obtain ⟨C,dc,eq,lt⟩ := h (N+1) (by omega) T hd ht
  exact (not_le_of_gt lt) (largest C dc eq)
