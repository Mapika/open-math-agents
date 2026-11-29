import OMAStatements.S_oeis_a366704

/-!
# Exact finite sphinx frame counts

Craig Knecht supplied the conjectures and published numerical tiling data for
[OEIS A366704](https://oeis.org/A366704). The registered source, contributed by
darylmartis, counts unordered sets of physical placements. The first-cell
decomposition and arithmetic description of the triangular frame come from
the formal geometric proof for the associated strip reduction.

For each frame, a bijective index lists the cells. At each occupied cell the
kernel checks the entire list of eligible source poses, then verifies every
node of an adaptive exact-cover certificate. Strict loss of at least one cell
gives the well-founded counting argument, including when a node has no child.
-/

namespace KnechtCover
open Finset
variable {α : Type*} [DecidableEq α]

def family (A : Finset (Finset α)) (B : Finset α) : Finset (Finset (Finset α)) :=
  A.powerset.filter fun s =>
    s.biUnion id = B ∧ ∀ t ∈ s, ∀ u ∈ s, t ≠ u → Disjoint t u

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mem_family {A : Finset (Finset α)} {B : Finset α} {s : Finset (Finset α)} :
    s ∈ family A B ↔ s ⊆ A ∧ s.biUnion id = B ∧ ∀ t ∈ s, ∀ u ∈ s, t ≠ u → Disjoint t u := by
  simp [family]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tile_subset {A : Finset (Finset α)} {B : Finset α} {s : Finset (Finset α)} {t : Finset α}
    (hs : s ∈ family A B) (ht : t ∈ s) : t ⊆ B := by
  rw [← (mem_family.mp hs).2.1]
  exact subset_biUnion_of_mem id ht

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_unique {A : Finset (Finset α)} {B : Finset α} {s : Finset (Finset α)} {p : α}
    (hs : s ∈ family A B) (hp : p ∈ B) : ∃! t, t ∈ s ∧ p ∈ t := by
  obtain ⟨_,hB,dis⟩ := mem_family.mp hs
  rw [← hB, mem_biUnion] at hp
  obtain ⟨t,ht,hp⟩ := hp
  refine ⟨t,⟨ht,hp⟩,?_⟩
  rintro u ⟨hu,hpu⟩
  by_contra hu'
  exact Finset.disjoint_left.mp (dis u hu t ht hu') hpu hp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem erase_tile {A : Finset (Finset α)} {B : Finset α} {s : Finset (Finset α)} {t : Finset α}
    (hs : s ∈ family A B) (ht : t ∈ s) : s.erase t ∈ family A (B \ t) := by
  obtain ⟨hA,hB,dis⟩ := mem_family.mp hs
  apply mem_family.mpr
  refine ⟨(erase_subset ..).trans hA,?_,fun u hu v hv => dis u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)⟩
  ext p
  simp only [mem_biUnion, id_eq, mem_erase, mem_sdiff]
  constructor
  · rintro ⟨u,⟨une,us⟩,pu⟩
    refine ⟨?_,fun pt => Finset.disjoint_left.mp (dis u us t ht une) pu pt⟩
    rw [← hB, mem_biUnion]
    exact ⟨u,us,pu⟩
  · rintro ⟨pb,pt⟩
    rw [← hB, mem_biUnion] at pb
    obtain ⟨u,us,pu⟩ := pb
    exact ⟨u,⟨fun h => pt (h ▸ pu),us⟩,pu⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem insert_tile {A : Finset (Finset α)} {B t : Finset α} {s : Finset (Finset α)}
    (hs : s ∈ family A (B \ t)) (ht : t ∈ A) (sub : t ⊆ B) :
    insert t s ∈ family A B := by
  obtain ⟨hA,hB,dis⟩ := mem_family.mp hs
  have dj {u} (hu : u ∈ s) : Disjoint u t := by
    apply Finset.disjoint_left.mpr
    intro p pu
    exact (Finset.mem_sdiff.mp (tile_subset hs hu pu)).2
  apply mem_family.mpr
  refine ⟨insert_subset ht hA,?_,?_⟩
  · rw [biUnion_insert, hB]
    exact union_sdiff_of_subset sub
  · intro u hu v hv neq
    rcases mem_insert.mp hu with rfl|hu
    · rcases mem_insert.mp hv with eq|hv
      · exact (neq eq.symm).elim
      · exact (dj hv).symm
    · rcases mem_insert.mp hv with rfl|hv
      · exact dj ((mem_insert.mp hu).resolve_left neq)
      · exact dis u hu v hv neq

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_first (A : Finset (Finset α)) (B : Finset α) (p : α) (hp : p ∈ B) :
    (family A B).card = ∑ t ∈ A.filter (fun t => p ∈ t ∧ t ⊆ B), (family A (B \ t)).card := by
  classical
  let choices := A.filter (fun t => p ∈ t ∧ t ⊆ B)
  let pairs := choices.sigma (fun t => family A (B \ t))
  suffices h : pairs.card = (family A B).card by
    simpa [pairs, choices] using h.symm
  apply Finset.card_bij (fun z _ => insert z.1 z.2)
  · rintro ⟨t,s⟩ hz
    obtain ⟨ht,hs⟩ := mem_sigma.mp hz
    obtain ⟨ht,_,hsub⟩ := mem_filter.mp ht
    exact insert_tile hs ht hsub
  · rintro ⟨t,s⟩ hz ⟨u,r⟩ hy eq
    obtain ⟨ht,hs⟩ := mem_sigma.mp hz
    obtain ⟨hu,hr⟩ := mem_sigma.mp hy
    obtain ⟨ht,pt,st⟩ := mem_filter.mp ht
    obtain ⟨hu,pu,su⟩ := mem_filter.mp hu
    change insert t s = insert u r at eq
    have hcover := insert_tile hs ht st
    have uu : u ∈ insert t s := eq.symm ▸ mem_insert_self ..
    have tu : t = u := (piece_unique hcover hp).unique ⟨mem_insert_self ..,pt⟩ ⟨uu,pu⟩
    subst u
    have absent {v : Finset (Finset α)} (hv : v ∈ family A (B \ t)) : t ∉ v :=
      fun tin => (mem_sdiff.mp (tile_subset hv tin pt)).2 pt
    have se := congrArg (fun z : Finset (Finset α) => z.erase t) eq
    simp only [erase_insert (absent hs), erase_insert (absent hr)] at se
    cases se
    rfl
  · intro s hs
    obtain ⟨t,⟨ht,pt⟩,_⟩ := piece_unique hs hp
    refine ⟨⟨t,s.erase t⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨(mem_family.mp hs).1 ht,pt,tile_subset hs ht⟩,erase_tile hs ht⟩,?_⟩
    exact insert_erase ht

open OMA.S_oeis_a366704

def placements (n : ℕ) := ((frame n).biUnion copiesAt).filter (· ⊆ frame n)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem source_count (n : ℕ) : a n = (family (placements n) (frame n)).card := rfl

end KnechtCover


namespace KnechtGeometry
open Finset OMA.S_oeis_a366704

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mem_triangle_iff (n : ℕ) (p : Point) : p ∈ triangle n ↔
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 % 3 = p.2 % 3 ∧ p.1 % 3 ≠ 0 ∧ p.1+p.2 < 3*(n:ℤ) := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩, hm, rfl⟩ := mem_image.mp h
    obtain ⟨_,he,hn,hs⟩ := mem_filter.mp hm
    dsimp at he hn hs ⊢
    omega
  · rintro ⟨hx,hy,he,hn,hs⟩
    apply mem_image.mpr
    refine ⟨(p.1.toNat,p.2.toNat),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,?_⟩,?_⟩
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · exact Prod.ext (Int.toNat_of_nonneg hx) (Int.toNat_of_nonneg hy)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mem_frame_iff (n : ℕ) (p : Point) : p ∈ frame n ↔
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 % 3 = p.2 % 3 ∧ p.1 % 3 ≠ 0 ∧
    p.1+p.2 < 3*((n:ℤ)+12) ∧
    (p.1/3 < 4 ∨ p.2/3 < 4 ∨ (3*((n:ℤ)+12)-p.1-p.2)/3 < 4) := by
  simp only [frame, mem_sdiff, mem_triangle_iff, Nat.cast_add, Nat.cast_ofNat, mem_image]
  constructor
  · rintro ⟨⟨hx,hy,he,hn,hs⟩,inner⟩
    refine ⟨hx,hy,he,hn,hs,?_⟩
    by_contra! h
    apply inner
    refine ⟨(p.1-12,p.2-12), ?_,?_⟩
    · have hphase : p.1%3=1 ∨ p.1%3=2 := by omega
      dsimp
      rcases hphase with hphase|hphase <;> omega
    · ext <;> simp
  · rintro ⟨hx,hy,he,hn,hs,short⟩
    refine ⟨⟨hx,hy,he,hn,hs⟩,?_⟩
    rintro ⟨⟨a,b⟩,mem,h⟩
    obtain ⟨ha,hb,_,_,hc⟩ := mem
    obtain ⟨hx',hy'⟩ := Prod.mk.inj (show (a+12,b+12) = (p.1,p.2) from h)
    dsimp at ha hb hc
    omega

end KnechtGeometry


namespace KnechtGeometry
open Finset OMA.S_oeis_a366704
abbrev Pose := Fin 6 × Bool

def move (g : Pose) (d p : Point) : Point :=
  (orient g p).1 + 3*d.1 |> fun x => (x,(orient g p).2 + 3*d.2)
def tile (g : Pose) (d : Point) : Finset Point := sphinx.image (move g d)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_mem (g : Pose) (d : Point) : move g d (1,1) ∈ tile g d :=
  mem_image_of_mem _ (by decide : ((1,1):Point) ∈ sphinx)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tile_copies (g : Pose) (d : Point) : tile g d ∈ copiesAt (move g d (1,1)) := by
  apply mem_image.mpr
  refine ⟨g,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · dsimp [move]
    constructor <;> omega
  · apply Finset.image_congr
    intro p _
    ext <;> simp [move] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mem_placements_iff (n : ℕ) (t : Finset Point) :
    t ∈ KnechtCover.placements n ↔ t ⊆ frame n ∧ ∃ g d, t = tile g d := by
  constructor
  · intro ht
    obtain ⟨hc,hs⟩ := mem_filter.mp ht
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hc
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hg
    refine ⟨hs,g,((a.1-(orient g (1,1)).1)/3,(a.2-(orient g (1,1)).2)/3),?_⟩
    apply Finset.image_congr
    intro p _
    ext <;> dsimp [move] <;> omega
  · rintro ⟨hs,g,d,rfl⟩
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,hs (anchor_mem g d),tile_copies g d⟩,hs⟩

end KnechtGeometry


namespace SphinxSeed
open Finset KnechtCover

def support (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

@[simp] theorem mem_support {i n : ℕ} : i ∈ support n ↔ n.testBit i := by
  simp [support]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem support_inj : Function.Injective support := by
  intro a b h
  apply Nat.eq_of_testBit_eq
  intro i
  have eqv : i ∈ support a ↔ i ∈ support b := by rw [h]
  simpa using eqv

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem subset_mask {t b : ℕ} : support t ⊆ support b ↔ b &&& t = t := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    by_cases ht : t.testBit i
    · have hb := mem_support.mp (h (mem_support.mpr ht))
      simp [hb,ht]
    · simp_all
  · intro h i hi
    have he := congrArg (fun n : ℕ => n.testBit i) h
    simp only [Nat.testBit_land] at he
    have ht := mem_support.mp hi
    simp [ht] at he
    exact mem_support.mpr he

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem erase_mask {t b : ℕ} (h : b &&& t = t) : support (b ^^^ t) = support b \ support t := by
  ext i
  simp only [mem_support, Nat.testBit_xor, mem_sdiff]
  have imp : t.testBit i → b.testBit i := fun hi =>
    mem_support.mp (subset_mask.mpr h (mem_support.mpr hi))
  cases h₁ : b.testBit i <;> cases h₂ : t.testBit i <;> simp_all

def maskCount (A : Finset ℕ) (b : ℕ) : ℕ := (family (A.image support) (support b)).card

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mask_empty (A : Finset ℕ) (ha : 0 ∉ A) : maskCount A 0 = 1 := by
  have hz : support 0 = ∅ := by ext i; simp
  have hf : family (A.image support) ∅ = {∅} := by
    ext s
    rw [mem_singleton, mem_family]
    constructor
    · rintro ⟨hs,hb,_⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨a,haa,rfl⟩ := mem_image.mp (hs ht)
      have h := subset_biUnion_of_mem (s:=s) id ht
      rw [hb] at h
      exact ha ((support_inj ((subset_empty.mp h).trans hz.symm)) ▸ haa)
    · rintro rfl; simp
  simp [maskCount,hz,hf]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mask_step (A : Finset ℕ) {b i : ℕ} (hi : b.testBit i)
    (rows : List ℕ) (hn : rows.Nodup)
    (hc : ∀ t, (t ∈ rows ∧ b &&& t = t) ↔ (t ∈ A ∧ t.testBit i ∧ b &&& t=t)) :
    maskCount A b = ((rows.filter (fun t => b &&& t == t)).map fun t => maskCount A (b ^^^ t)).sum := by
  let chosen := rows.filter (fun t => b &&& t == t)
  have he : ((A.image support).filter (fun t => i ∈ t ∧ t ⊆ support b)) =
      chosen.toFinset.image support := by
    ext t
    simp only [mem_filter,mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,hip,hsub⟩
      have hh := (hc q).mpr ⟨hq,mem_support.mp hip,subset_mask.mp hsub⟩
      exact ⟨q, List.mem_filter.mpr ⟨hh.1, by simpa using hh.2⟩,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨hm,ha⟩ := List.mem_filter.mp hq
      have hh := (hc q).mp ⟨hm, by simpa using ha⟩
      exact ⟨⟨q,hh.1,rfl⟩,mem_support.mpr hh.2.1,subset_mask.mpr hh.2.2⟩
  change (family _ _).card = _
  rw [count_first _ _ i (mem_support.mpr hi),he,sum_image support_inj.injOn]
  rw [← List.sum_toFinset _ (hn.filter _)]
  apply sum_congr rfl
  intro t ht
  have hh := (List.mem_filter.mp (List.mem_toFinset.mp ht)).2
  rw [maskCount,erase_mask (by simpa using hh)]
end SphinxSeed

namespace SphinxSeed
open Finset KnechtCover
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem family_image (f : α ↪ β) (A : Finset (Finset α)) (B : Finset α) :
    (family (A.image (Finset.map f)) (B.map f)).card = (family A B).card := by
  have hi : Function.Injective (Finset.map f) := Finset.map_injective f
  let F (S : Finset (Finset α)) := S.image (Finset.map f)
  have hb (S : Finset (Finset α)) : (F S).biUnion id = (S.biUnion id).map f := by
    ext p
    simp only [F, mem_biUnion,mem_image, id_eq,mem_map]
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,hp⟩
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hp
      exact ⟨v,⟨u,hu,hv⟩,rfl⟩
    · rintro ⟨v,⟨u,hu,hv⟩,rfl⟩
      exact ⟨u.map f,⟨u,hu,rfl⟩,mem_map.mpr ⟨v,hv,rfl⟩⟩
  have mem_iff (S : Finset (Finset α)) :
      F S ∈ family (A.image (Finset.map f)) (B.map f) ↔ S ∈ family A B := by
    rw [mem_family, mem_family, hb]
    constructor
    · rintro ⟨sub,eq,dis⟩
      refine ⟨fun t ht => ?_, hi eq, ?_⟩
      · obtain ⟨u,hu,he⟩ := mem_image.mp (sub (mem_image_of_mem _ ht))
        exact hi he ▸ hu
      · intro t ht u hu ne
        have dd := dis _ (mem_image_of_mem _ ht) _ (mem_image_of_mem _ hu) (hi.ne ne)
        exact (Finset.disjoint_map f).mp dd
    · rintro ⟨sub,eq,dis⟩
      refine ⟨image_mono _ sub, congrArg _ eq, ?_⟩
      rintro _ hh _ hj ne
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hh
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      exact (Finset.disjoint_map f).mpr (dis t ht u hu (fun h => ne (congrArg _ h)))
  have hset : family (A.image (Finset.map f)) (B.map f) = (family A B).image F := by
    ext U
    constructor
    · intro hU
      let T := A.filter fun t => t.map f ∈ U
      have he : F T = U := by
        ext v
        constructor
        · rintro hv
          obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
          exact (mem_filter.mp ht).2
        · intro hv
          obtain ⟨q,hq,rfl⟩ := mem_image.mp ((mem_family.mp hU).1 hv)
          exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,hv⟩,rfl⟩
      exact mem_image.mpr ⟨T,(mem_iff T).mp (he ▸ hU),he⟩
    · rintro h
      obtain ⟨T,hT,rfl⟩ := mem_image.mp h
      exact (mem_iff _).mpr hT
  rw [hset,card_image_of_injective]
  exact Finset.image_injective hi

def encode (s : Finset ℕ) := ∑ i ∈ s, 2^i

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem support_encode (s : Finset ℕ) : support (encode s) = s := by
  exact Finset.equivBitIndices.apply_symm_apply s

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem source_mask (f : OMA.S_oeis_a366704.Point ↪ ℕ) (n : ℕ) :
    OMA.S_oeis_a366704.a n =
      maskCount ((placements n).image (fun t => encode (t.map f))) (encode ((OMA.S_oeis_a366704.frame n).map f)) := by
  rw [source_count,maskCount,support_encode,Finset.image_image]
  simp only [Function.comp_def,support_encode]
  exact (family_image f _ _).symm
end SphinxSeed

namespace SphinxSeed
open Finset KnechtCover KnechtGeometry OMA.S_oeis_a366704

def shifted (v : Point) (g : Pose) (s : Point) : Point :=
  ((v.1-(orient g s).1)/3,(v.2-(orient g s).2)/3)

def around (v : Point) : Finset (Finset Point) :=
  (Finset.univ : Finset Pose).biUnion fun g =>
    (sphinx.filter (fun s => move g (shifted v g s) s = v)).image (fun s => tile g (shifted v g s))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem around_iff {v : Point} {T : Finset Point} :
    T ∈ around v ↔ v ∈ T ∧ ∃ g d, T = tile g d := by
  constructor
  · intro ht
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hg
    obtain ⟨hs,he⟩ := mem_filter.mp hs
    exact ⟨mem_image.mpr ⟨s,hs,he⟩,g,_,rfl⟩
  · rintro ⟨hv,g,d,rfl⟩
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    have he : shifted (move g d s) g s = d := by
      ext <;> dsimp [shifted,move] <;> omega
    apply mem_biUnion.mpr
    refine ⟨g,mem_univ _,mem_image.mpr ⟨s,mem_filter.mpr ⟨hs,?_⟩,?_⟩⟩
    · rw [he]
    · rw [he]

def onFrame (n : ℕ) (p : Point) : Prop :=
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 % 3 = p.2 % 3 ∧ p.1 % 3 ≠ 0 ∧
    p.1+p.2 < 3*((n:ℤ)+12) ∧
    (p.1/3 < 4 ∨ p.2/3 < 4 ∨ (3*((n:ℤ)+12)-p.1-p.2)/3 < 4)
instance (n : ℕ) (p : Point) : Decidable (onFrame n p) := by unfold onFrame; infer_instance

def nearMasks (n : ℕ) (f : Point ↪ ℕ) (p : Point) : Finset ℕ :=
  ((around p).filter fun T => ∀ v ∈ T, onFrame n v).image (fun T => encode (T.map f))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem near_iff {n : ℕ} {p : Point} {f : Point ↪ ℕ} {z : ℕ} :
    z ∈ nearMasks n f p ↔ z ∈ (placements n).image (fun T => encode (T.map f)) ∧ z.testBit (f p) := by
  constructor
  · intro hz
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hc⟩ := mem_filter.mp ht
    obtain ⟨hp,hr⟩ := around_iff.mp ha
    constructor
    · exact mem_image.mpr ⟨T,(mem_placements_iff n T).mpr ⟨fun q hq => (mem_frame_iff n q).mpr (hc q hq),hr⟩,rfl⟩
    · apply mem_support.mp
      rw [support_encode]
      exact mem_map.mpr ⟨p,hp,rfl⟩
  · rintro ⟨hz,hb⟩
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨hs,hg⟩ := (mem_placements_iff n T).mp ht
    have hp := mem_support.mpr hb
    rw [support_encode] at hp
    apply mem_image.mpr
    exact ⟨T,mem_filter.mpr ⟨around_iff.mpr ⟨(by simpa using hp),hg⟩,fun v hv => (mem_frame_iff n v).mp (hs hv)⟩,rfl⟩
end SphinxSeed

namespace SphinxSeed
open Finset KnechtCover KnechtGeometry OMA.S_oeis_a366704

/-- The auxiliary map may be chosen for fast integer lookup. An incorrect index
falls back outside the range occupied by the listed cells. -/
def lookupEmbed {α : Type*} [DecidableEq α] [Encodable α] (points : Array α) (idx : α → ℕ) : α ↪ ℕ where
  toFun p := if points[idx p]? = some p then idx p else points.size + Encodable.encode p
  inj' := by
    intro p q
    by_cases hp : points[idx p]? = some p <;> by_cases hq : points[idx q]? = some q
    · simp only [hp,hq,if_true]
      intro he
      exact Option.some.inj (hp.symm.trans ((congrArg (fun j : ℕ => points[j]?) he).trans hq))
    · simp only [hp,hq,if_true,if_false]
      have := Array.getElem?_eq_some_iff.mp hp
      obtain ⟨_,_⟩ := this; omega
    · simp only [hp,hq,if_true,if_false]
      obtain ⟨_,_⟩ := Array.getElem?_eq_some_iff.mp hq
      omega
    · simpa [hp,hq] using (@Encodable.encode_injective α _ p q)

@[simp] theorem lookup_apply {α : Type*} [DecidableEq α] [Encodable α] (P : Array α) (idx : α → ℕ) (p : α) :
    lookupEmbed P idx p = (if P[idx p]? = some p then idx p else P.size + Encodable.encode p) := rfl

def bwidth (n : ℕ) := 3*(n+12)

def ScanFrame (n : ℕ) (P : Array Point) (idx : Point → ℕ) : Prop :=
  (∀ i : Fin P.size, onFrame n P[i] ∧ idx P[i] = i.val) ∧
    ∀ x y : Fin (bwidth n), let p : Point := (x.val,y.val)
      onFrame n p → P[idx p]? = some p
instance (n : ℕ) (P : Array Point) (idx : Point → ℕ) : Decidable (ScanFrame n P idx) := by
  unfold ScanFrame; infer_instance

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem frame_lookup {n : ℕ} {P : Array Point} {idx : Point → ℕ} (hc : ScanFrame n P idx) :
    ∀ p ∈ frame n, P[idx p]? = some p := by
  intro p hp
  obtain ⟨hx,hy,_,_,hs,_⟩ := (mem_frame_iff n p).mp hp
  have ix : p.1.toNat < bwidth n := by dsimp [bwidth]; omega
  have iy : p.2.toNat < bwidth n := by dsimp [bwidth]; omega
  have H := hc.2 ⟨_,ix⟩ ⟨_,iy⟩
  cases p with | mk x y =>
    simpa [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy] using H ((by
      simpa [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy,onFrame] using (mem_frame_iff n _).mp hp))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mapped_frame {n : ℕ} {P : Array Point} {idx : Point → ℕ} (hc : ScanFrame n P idx) :
    (frame n).map (lookupEmbed P idx) = range P.size := by
  ext i
  constructor
  · rintro h
    obtain ⟨p,hp,rfl⟩ := mem_map.mp h
    have hpi := frame_lookup hc p hp
    obtain ⟨hpos,_⟩ := Array.getElem?_eq_some_iff.mp hpi
    simpa [hpi] using hpos
  · intro h
    have hi := mem_range.mp h
    obtain ⟨hp,hr⟩ := hc.1 ⟨i,hi⟩
    refine mem_map.mpr ⟨P[i],(mem_frame_iff n _).mpr hp,?_⟩
    change idx P[i] = i at hr
    simp [hr,hi]

end SphinxSeed

namespace SphinxSeed
open Finset KnechtCover KnechtGeometry OMA.S_oeis_a366704

def plus (q : Point) (T : Finset Point) := T.image fun p => p+q

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tile_translate (g : Pose) (d k : Point) :
    plus ((3*k.1,3*k.2):Point) (tile g d) = tile g (d+k) := by
  rw [plus,tile,tile,image_image]
  apply image_congr
  intro p _
  ext <;> simp [move] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem around_translate (v k : Point) :
    around (v+(3*k.1,3*k.2)) =
      (around v).image (plus ((3*k.1,3*k.2):Point)) := by
  ext T
  constructor
  · intro hh
    obtain ⟨hv,g,d,rfl⟩ := around_iff.mp hh
    let T' := tile g (d-k)
    have he : plus ((3*k.1,3*k.2):Point) T' = tile g d := by
      simp [T',tile_translate]
    apply mem_image.mpr
    refine ⟨T',around_iff.mpr ⟨?_,g,(d-k),rfl⟩,he⟩
    rw [←he] at hv
    obtain ⟨q,hq,hh⟩ := mem_image.mp hv
    exact add_right_cancel hh ▸ hq
  · rintro h
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    obtain ⟨hv,g,d,rfl⟩ := around_iff.mp hT
    exact around_iff.mpr ⟨mem_image_of_mem _ hv,g,d+k,tile_translate ..⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem frame_query {n : ℕ} {P : Array Point} {idx : Point → ℕ} (hc : ScanFrame n P idx) (q : Point) :
    P[idx q]? = some q ↔ q ∈ frame n := by
  refine ⟨?_,frame_lookup hc q⟩
  intro h
  obtain ⟨hlt,hq⟩ := Array.getElem?_eq_some_iff.mp h
  exact hq ▸ (mem_frame_iff n _).mpr (hc.1 ⟨_,hlt⟩).1

def maskList (P : Array Point) (idx : Point → ℕ) (q : Point) : List Point → Option ℕ
  | [] => some 0
  | p::ps =>
    let v := p+q
    let i := idx v
    if P[i]? = some v then (maskList P idx q ps).map (fun b => b ||| (1 <<< i)) else none

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem support_join (z i : ℕ) :
    support (z ||| (1 <<< i)) = insert i (support z) := by
  ext j
  simp only [mem_support,Nat.testBit_lor,Bool.or_eq_true,Nat.one_shiftLeft,
    Nat.testBit_two_pow, decide_eq_true_eq, mem_insert]
  tauto

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem maskList_spec {n : ℕ} {P : Array Point} {idx : Point → ℕ} (hc : ScanFrame n P idx)
    (q : Point) (ps : List Point) (b : ℕ) :
    maskList P idx q ps = some b ↔
      (∀ t ∈ ps, t+q ∈ frame n) ∧
      support b = (plus q ps.toFinset).map (lookupEmbed P idx) := by
  induction ps generalizing b with
  | nil =>
    have hz : support 0 = ∅ := by ext i; simp
    simp only [maskList,Option.some.injEq,List.not_mem_nil,false_implies,forall_const,true_and,
      List.toFinset_nil,plus,image_empty,map_empty]
    rw [← hz]
    exact ⟨fun h => congrArg support h.symm,fun h => (support_inj h).symm⟩
  | cons p ps ih =>
    by_cases hp : P[idx (p+q)]? = some (p+q)
    · have hb := (frame_query hc _).mp hp
      have hf : lookupEmbed P idx (p+q) = idx (p+q) := by simp [hp]
      have hi : plus q (p::ps).toFinset = insert (p+q) (plus q ps.toFinset) := by
        simp only [List.toFinset_cons,plus,image_insert]
      simp only [maskList,if_pos hp, List.mem_cons, forall_eq_or_imp, hb, true_and,
        hi, map_insert, hf]
      constructor
      · intro h
        obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hps,he⟩ := (ih _).mp hz
        exact ⟨hps, (support_join ..).trans (congrArg (insert _) he)⟩
      · rintro ⟨hps,he⟩
        let z := encode ((plus q ps.toFinset).map (lookupEmbed P idx))
        have hz := (ih z).mpr ⟨hps, support_encode _⟩
        rw [hz]; simp only [Option.map_some, Option.some.injEq]
        apply support_inj
        rw [support_join,he]
        exact congrArg (insert _) (support_encode _)
    · have hb := mt (frame_query hc _).mpr hp
      simp [maskList,hp,hb]
end SphinxSeed

namespace SphinxSeed
open Finset KnechtCover KnechtGeometry OMA.S_oeis_a366704
def phase1 : List (List Point) := [[(0,0),(1,1),(3,0),(3,3),(4,1),(6,0)],[(0,0),(0,3),(1,1),(3,0),(4,1),(6,0)],[(0,0),(0,3),(1,1),(3,0),(4,-2),(6,-3)],[(0,0),(0,3),(0,6),(1,1),(1,4),(3,3)],[(0,0),(0,3),(0,6),(1,1),(1,4),(3,0)],[(0,0),(1,-2),(3,-6),(3,-3),(4,-5),(6,-6)],[(-2,4),(0,0),(0,3),(1,-2),(1,1),(1,4)],[(-3,6),(-2,4),(0,0),(0,3),(1,1),(3,0)],[(0,-3),(0,0),(1,-2),(3,-3),(4,-2),(6,-3)],[(0,-3),(0,0),(1,-2),(3,-3),(4,-5),(6,-6)],[(0,-3),(0,0),(0,3),(1,-2),(1,1),(3,0)],[(0,-3),(0,0),(0,3),(1,-2),(1,1),(3,-3)],[(-2,1),(0,0),(1,1),(3,0),(4,-2),(4,1)],[(-2,1),(0,0),(1,-2),(3,-3),(4,-5),(4,-2)],[(-2,1),(0,0),(1,-2),(1,1),(3,0),(4,1)],[(-2,1),(0,0),(1,-2),(1,1),(3,-3),(4,-5)],[(-2,1),(0,0),(0,3),(1,-2),(1,1),(1,4)],[(-2,1),(0,-3),(0,0),(1,-5),(1,-2),(1,1)],[(-3,3),(-2,1),(0,-3),(0,0),(1,-2),(3,-3)],[(0,-6),(0,-3),(0,0),(1,-5),(1,-2),(3,-3)],[(0,-6),(0,-3),(0,0),(1,-5),(1,-2),(3,-6)],[(-2,-2),(0,-3),(0,0),(1,-5),(1,-2),(1,1)],[(-3,0),(-2,1),(0,0),(0,3),(1,1),(3,0)],[(-3,0),(-3,3),(-2,1),(0,0),(1,1),(3,0)],[(-3,0),(-3,3),(-2,1),(0,0),(1,-2),(3,-3)],[(-3,0),(-3,3),(-3,6),(-2,1),(-2,4),(0,0)],[(-5,4),(-3,3),(-2,1),(0,0),(1,-2),(1,1)],[(-5,4),(-3,3),(-2,1),(-2,4),(0,0),(1,-2)],[(-6,6),(-5,4),(-3,0),(-3,3),(-2,1),(0,0)],[(-3,-3),(-2,-2),(0,-3),(0,0),(1,-2),(3,-3)],[(-3,-3),(-3,0),(-3,3),(-2,-2),(-2,1),(0,0)],[(-5,1),(-3,0),(-2,1),(0,0),(1,-2),(1,1)],[(-5,1),(-3,0),(-2,-2),(-2,1),(0,0),(1,1)],[(-6,3),(-6,6),(-5,4),(-3,3),(-2,1),(0,0)],[(-6,0),(-5,1),(-3,0),(-3,3),(-2,1),(0,0)],[(-6,0),(-6,3),(-5,1),(-3,0),(-2,1),(0,0)]]
def phase2 : List (List Point) := [[(0,0),(2,-1),(3,0),(5,-1),(6,-3),(6,0)],[(0,0),(2,-1),(3,-3),(5,-4),(6,-6),(6,-3)],[(0,0),(2,-1),(3,-3),(3,0),(5,-1),(6,0)],[(0,0),(2,-1),(3,-3),(3,0),(5,-4),(6,-6)],[(0,0),(2,-1),(2,2),(3,-3),(3,0),(3,3)],[(0,0),(2,-4),(2,-1),(3,-6),(3,-3),(3,0)],[(-1,2),(0,0),(2,-4),(2,-1),(3,-3),(5,-4)],[(-3,6),(-1,2),(-1,5),(0,0),(0,3),(0,6)],[(-1,-1),(0,0),(2,-1),(2,2),(3,0),(5,-1)],[(-1,-1),(-1,2),(0,0),(2,-1),(3,0),(5,-1)],[(-1,-1),(-1,2),(0,0),(2,-1),(3,-3),(5,-4)],[(-1,-1),(-1,2),(-1,5),(0,0),(0,3),(2,2)],[(-1,-1),(-1,2),(-1,5),(0,0),(0,3),(2,-1)],[(-3,3),(-1,2),(0,0),(2,-1),(3,-3),(3,0)],[(-3,3),(-1,2),(0,0),(0,3),(2,2),(3,3)],[(-3,3),(-1,2),(0,0),(0,3),(2,-1),(3,-3)],[(-3,3),(-1,2),(-1,5),(0,0),(0,3),(0,6)],[(-3,3),(-1,-1),(-1,2),(0,-3),(0,0),(0,3)],[(-4,5),(-3,3),(-1,-1),(-1,2),(0,0),(2,-1)],[(-1,-4),(-1,-1),(-1,2),(0,-3),(0,0),(2,-1)],[(-1,-4),(-1,-1),(-1,2),(0,-3),(0,0),(2,-4)],[(-3,0),(-1,-1),(0,0),(2,-1),(3,-3),(3,0)],[(-3,0),(-1,-1),(0,-3),(0,0),(2,-1),(3,0)],[(-3,0),(-1,-1),(0,-3),(0,0),(2,-4),(3,-6)],[(-3,0),(-1,-1),(-1,2),(0,-3),(0,0),(0,3)],[(-3,0),(-1,-4),(-1,-1),(0,-6),(0,-3),(0,0)],[(-4,2),(-4,5),(-3,3),(-1,2),(0,0),(2,-1)],[(-6,6),(-4,5),(-3,3),(-1,2),(0,0),(0,3)],[(-6,6),(-4,5),(-3,3),(-3,6),(-1,2),(0,0)],[(-3,-3),(-1,-4),(-1,-1),(0,-6),(0,-3),(0,0)],[(-4,-1),(-3,0),(-1,-1),(-1,2),(0,0),(2,-1)],[(-4,-1),(-4,2),(-3,0),(-1,-1),(0,0),(2,-1)],[(-6,3),(-4,2),(-3,3),(-1,2),(0,0),(0,3)],[(-6,3),(-4,2),(-3,0),(-1,-1),(0,-3),(0,0)],[(-6,0),(-4,-1),(-3,0),(-1,-1),(0,-3),(0,0)],[(-6,0),(-4,-1),(-3,-3),(-3,0),(-1,-1),(0,0)]]
def phase (e : ℤ) := if e=1 then phase1 else phase2
def shapes (e : ℤ) (p : Point) := ((phase e).map fun u => plus p u.toFinset).toFinset
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem p1 : shapes 1 (1,1) = around (1,1) := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem p2 : shapes 2 (2,2) = around (2,2) := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem plus_add (q v : Point) (T : Finset Point) : plus q (plus v T) = plus (v+q) T := by
  unfold plus
  rw [image_image]
  apply image_congr
  intro t _
  exact add_assoc .. 

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem shapes_around {n : ℕ} {p : Point} (hp : onFrame n p) : shapes (p.1%3) p = around p := by
  let e := p.1%3
  let v : Point := (e,e)
  let k : Point := (p.1/3,p.2/3)
  let q : Point := (3*k.1,3*k.2)
  have he : e=1 ∨ e=2 := by rcases hp with ⟨_,_,_,h,_⟩; dsimp [e]; omega
  have hvq : v+q = p := by
    obtain ⟨_,_,he,_,_⟩ := hp
    ext <;> dsimp [v,q,k,e] <;> omega
  have hh : shapes e v = around v := by rcases he with h|h <;> simp only [v,h] <;> first | exact p1 | exact p2
  change shapes e p = around p
  calc
    shapes e p = (shapes e v).image (plus q) := by
      ext T
      simp only [shapes, List.mem_toFinset, List.mem_map,mem_image, exists_exists_and_eq_and, plus_add, hvq]
    _ = around (v+q) := hh ▸ (around_translate v k).symm
    _ = around p := congrArg around hvq
def fastMasks (P : Array Point) (idx : Point → ℕ) (p : Point) :=
  ((phase (p.1%3)).filterMap (maskList P idx p)).toFinset

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem fast_eq {n : ℕ} {P : Array Point} {idx : Point → ℕ} (hc : ScanFrame n P idx)
    {p : Point} (hp : onFrame n p) :
    fastMasks P idx p = nearMasks n (lookupEmbed P idx) p := by
  ext b
  simp only [fastMasks,List.mem_toFinset,List.mem_filterMap,nearMasks,mem_image, mem_filter]
  constructor
  · rintro ⟨u,hu,hm⟩
    obtain ⟨hs,he⟩ := (maskList_spec hc p u b).mp hm
    refine ⟨plus p u.toFinset,⟨?_,?_⟩,support_inj ((support_encode _).trans he.symm)⟩
    · rw [← shapes_around hp]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)
    · intro t ht
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
      exact (mem_frame_iff n _).mp (hs v (List.mem_toFinset.mp hv))
  · rintro ⟨T,⟨hT,hf⟩,rfl⟩
    rw [←shapes_around hp] at hT
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT)
    refine ⟨u,hu,(maskList_spec hc p u _).mpr ⟨?_, support_encode _⟩⟩
    intro v hv
    exact (mem_frame_iff n _).mpr (hf _ (mem_image_of_mem _ (List.mem_toFinset.mpr hv)))
def maskFast (n : ℕ) (idx : Point → ℕ) (p : Point) : List Point → Option ℕ
  | [] => some 0
  | v::vs =>
    if onFrame n (v+p) then
      (maskFast n idx p vs).map (fun b => b ||| (1 <<< idx (v+p)))
    else none

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem maskFast_eq {n : ℕ} {P : Array Point} {idx : Point → ℕ}
    (hc : ScanFrame n P idx) (p : Point) (vs : List Point) :
    maskFast n idx p vs = maskList P idx p vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have h : onFrame n (v+p) ↔ P[idx (v+p)]? = some (v+p) :=
      (mem_frame_iff n _).symm.trans (frame_query hc _).symm
    simp only [maskFast,maskList,h,ih]
end SphinxSeed

namespace SphinxSeed
def block (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => f (start+k) && block f start k

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem block_iff (f : ℕ → Bool) (s k : ℕ) :
    block f s k = true ↔ ∀ j, s ≤ j → j < s+k → f j = true := by
  induction k with
  | zero => simp [block]; omega
  | succ k ih =>
    rw [block,Bool.and_eq_true_iff,ih]
    constructor
    · rintro ⟨last,earlier⟩ j hs hj
      rcases Nat.eq_or_lt_of_le (show j ≤ s+k by omega) with rfl|h
      · exact last
      · exact earlier _ hs h
    · intro h
      exact ⟨h _ (by omega) (by omega),fun j hs hj => h _ hs (by omega)⟩
end SphinxSeed

namespace SphinxSeed
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem blocks_all (f : ℕ → Bool) (start len : ℕ)
    (h : block f start len = true) : ∀ i, start ≤ i → i < start+len → f i := (block_iff f _ _).mp h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem merge_blocks (f : ℕ → Bool) {s m e : ℕ}
    (h1 : ∀ i, s ≤ i → i < m → f i) (h2 : ∀ i, m ≤ i → i < e → f i) :
    ∀ i, s ≤ i → i < e → f i := by
  intro i hs he
  exact if h : i < m then h1 _ hs h else h2 _ (Nat.le_of_not_gt h) he
end SphinxSeed

namespace SphinxSeed
open Finset KnechtCover KnechtGeometry OMA.S_oeis_a366704

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem encode_range (n : ℕ) : encode (range n) = 2^n-1 := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    dsimp [encode] at *
    rw [sum_range_succ, ih,pow_succ]
    have h := Nat.two_pow_pos n
    omega

end SphinxSeed

namespace SphinxSeed
open Finset KnechtCover KnechtGeometry OMA.S_oeis_a366704

/-- An exact-cover certificate may choose a different occupied cell at each node. -/
def branches (rs : List ℕ) (b : ℕ) :=
  (rs.filter fun t => b &&& t == t).map fun t => b ^^^ t

def ValidRows (N : ℕ) (A : Finset ℕ) (rs : ℕ → List ℕ) :=
  ∀ p < N, (rs p).Nodup ∧ ∀ t, t ∈ rs p ↔ t ∈ A ∧ t.testBit p

def checkAll (n : ℕ) (P : Array Point) (idx : Point → ℕ) (rows : ℕ → List ℕ) (i : ℕ) : Bool :=
  let p := P[i]?.getD (0,0)
  let computed := (phase (p.1%3)).filterMap (maskFast n idx p)
  let actual := rows i
  decide actual.Nodup && computed.all (fun m => actual.contains m) && actual.all (fun m => computed.contains m)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rows_from_geometry {n : ℕ} {P : Array Point} {idx : Point → ℕ} {rows : ℕ → List ℕ}
    (hc : ScanFrame n P idx) (h : ∀ i < P.size, checkAll n P idx rows i = true) :
    ValidRows P.size ((placements n).image fun T => encode (T.map (lookupEmbed P idx))) rows := by
  intro i hi
  let p := P[i]
  have hci := hc.1 ⟨i,hi⟩
  have self : lookupEmbed P idx p = i := by
    have hh : idx p = i := hci.2
    simp [p,show idx P[i] = i from hh,hi]
  have he := h i hi
  simp only [checkAll,Array.getElem?_eq_getElem hi,Option.getD_some,
    Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at he
  refine ⟨he.1.1,?_⟩
  intro t
  have geo : fastMasks P idx p = nearMasks n (lookupEmbed P idx) p := fast_eq hc hci.1
  have hh : maskFast n idx p = maskList P idx p := funext (maskFast_eq hc p)
  calc
    t ∈ rows i ↔ t ∈ fastMasks P idx p := by
      simp only [fastMasks,List.mem_toFinset,←hh]
      exact ⟨he.2 t,he.1.2 t⟩
    _ ↔ t ∈ nearMasks n (lookupEmbed P idx) p := by rw [geo]
    _ ↔ _ := by rw [near_iff,self]

end SphinxSeed
namespace SphinxSeed
open Finset KnechtGeometry OMA.S_oeis_a366704

/-- The two centroid phases biject together with the ordinary square grid. -/
def squareCell (n : ℕ) (p : ℕ × ℕ) : Point :=
  if p.1+p.2 < n then (3*(p.1:ℤ)+1,3*(p.2:ℤ)+1)
  else (3*((n:ℤ)-1-p.1)+2,3*((n:ℤ)-1-p.2)+2)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem triangle_area (n : ℕ) : (triangle n).card = n^2 := by
  let B := (range n) ×ˢ (range n)
  have he : B.image (squareCell n) = triangle n := by
    ext p
    rw [mem_image,mem_triangle_iff]
    constructor
    · rintro ⟨⟨a,b⟩,h,rfl⟩
      obtain ⟨ha,hb⟩ := mem_product.mp h
      have ax := mem_range.mp ha
      have bx := mem_range.mp hb
      unfold squareCell
      split <;> dsimp at * <;> omega
    · rintro ⟨hx,hy,he,hn,hs⟩
      have hp : p.1 % 3 = 1 ∨ p.1 % 3 = 2 := by omega
      rcases hp with hp|hp
      · refine ⟨((p.1/3).toNat,(p.2/3).toNat),mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,?_⟩
        · dsimp; omega
        · dsimp; omega
        · have hh : (p.1/3).toNat + (p.2/3).toNat < n := by omega
          ext <;> simp [squareCell,hh] <;> omega
      · refine ⟨(((n:ℤ)-1-p.1/3).toNat,((n:ℤ)-1-p.2/3).toNat),mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,?_⟩
        · dsimp; omega
        · dsimp; omega
        · have hh : ¬ ((n:ℤ)-1-p.1/3).toNat+((n:ℤ)-1-p.2/3).toNat < n := by omega
          ext <;> simp [squareCell,hh] <;> omega
  have inj : Function.Injective (squareCell n) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp only [squareCell] at h
    split at h <;> split at h <;> obtain ⟨h₁,h₂⟩ := Prod.mk.inj h <;> apply Prod.ext <;> omega
  rw [←he,card_image_of_injective _ inj,card_product]
  simp [sq]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem frame_area (n : ℕ) : (frame n).card = 24*n+144 := by
  have hs : (triangle n).image (fun p => p+(12,12)) ⊆ triangle (n+12) := by
    intro p hp
    obtain ⟨p,ht,rfl⟩ := mem_image.mp hp
    rw [mem_triangle_iff] at ht ⊢
    dsimp
    omega
  rw [frame,card_sdiff_of_subset hs,card_image_of_injective _ (add_left_injective _),triangle_area,triangle_area]
  have he : (n+12)^2 = n^2 + (24*n+144) := by ring
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem frame_by_area {n : ℕ} {P : Array Point} {idx : Point → ℕ}
    (size : P.size = 24*n+144) (h : ∀ i : Fin P.size, onFrame n P[i] ∧ idx P[i] = i.val) :
    ScanFrame n P idx := by
  refine ⟨h,?_⟩
  let img := univ.image (fun i : Fin P.size => P[i])
  have sub : img ⊆ frame n := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact (mem_frame_iff n _).mpr (h i).1
  have hi : Function.Injective (fun i : Fin P.size => P[i]) := by
    intro i j he
    apply Fin.ext
    exact (h i).2.symm.trans ((congrArg idx he).trans (h j).2)
  have hall : img = frame n := eq_of_subset_of_card_le sub (by
    rw [frame_area,←size,show img.card = P.size by rw [show img = _ from rfl,card_image_of_injective _ hi]; simp])
  intro x y
  dsimp only
  intro hp
  have hm := (mem_frame_iff n _).mpr hp
  rw [←hall] at hm
  obtain ⟨i,_,hh⟩ := mem_image.mp hm
  change P[idx ((x.val:ℤ),(y.val:ℤ))]? = some _
  rw [←hh,(h i).2]
  simp [i.isLt]
end SphinxSeed

namespace SphinxSeed
/-- Decode a small ordered row of fixed-width natural number fields. -/
def unpackRow (f : ℕ → ℕ) (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, bits => f (bits &&& ((1 <<< w)-1)) :: unpackRow f w k (bits >>> w)
end SphinxSeed

namespace SphinxSeed.BitStream
open SphinxSeed
open Finset KnechtCover KnechtGeometry OMA.S_oeis_a366704

/-- A block starts at one saved board, expands every legal child for each
selected cell, and may reference previously proved counts on smaller boards. -/
structure StreamCert where
  size : ℕ
  board : ℕ → ℕ
  value : ℕ → ℕ
  start : ℕ → ℕ
  length : ℕ → ℕ
  decode : ℕ → ℕ × ℕ

def streamRun (c : StreamCert) (rows : ℕ → List ℕ) (N root : ℕ) :
    ℕ → ℕ → List ℕ → ℕ → Option ℕ
  | 0, _, [], z => some z
  | 0, _, _::_, _ => none
  | _+1, _, [], _ => none
  | k+1, j, b::bs, z =>
    let t := (c.decode j).1
    let next := (c.decode j).2
    if t ≥ N then
      let i := t-N
      if i < c.size && c.board i == b && b < root then
        streamRun c rows N root k next bs (z+c.value i)
      else none
    else if b == 0 then streamRun c rows N root k next bs (z+1)
    else
      let p := b.log2-t
      if p < N && b.testBit p then
        streamRun c rows N root k next (branches (rows p) b ++ bs) z
      else none

def streamOK (c : StreamCert) (rows : ℕ → List ℕ) (N i : ℕ) : Bool :=
  streamRun c rows N (c.board i) (c.length i) (c.start i) [c.board i] 0 == some (c.value i)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem branch_sum {A : Finset ℕ} {N : ℕ} {r : ℕ → List ℕ} (h : ValidRows N A r)
    {p b : ℕ} (hp : p<N) (hb : b.testBit p) :
    ((branches (r p) b).map (maskCount A)).sum = maskCount A b := by
  rw [mask_step A hb (r p) (h p hp).1 (fun t => by rw [(h p hp).2 t]; tauto)]
  simp [branches,List.map_map,Function.comp_def]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem streamRun_sound {A : Finset ℕ} {N : ℕ} {rs : ℕ → List ℕ} (nz : 0 ∉ A)
    (h : ValidRows N A rs) (c : StreamCert) (root : ℕ)
    (smaller : ∀ i < c.size, c.board i < root → c.value i = maskCount A (c.board i))
    (k j : ℕ) (bs : List ℕ) (z out : ℕ) (run : streamRun c rs N root k j bs z = some out) :
    out = z + (bs.map (maskCount A)).sum := by
  induction k generalizing j bs z out with
  | zero => cases bs <;> simp_all [streamRun]
  | succ k ih =>
    cases bs with
    | nil => simp [streamRun] at run
    | cons b bs =>
      simp only [streamRun] at run
      split at run
      · split at run
        · rename_i hh
          simp only [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at hh
          rw [ih _ _ _ _ run,smaller _ hh.1.1 (hh.1.2 ▸ hh.2),hh.1.2]
          simp [Nat.add_assoc]
        · contradiction
      · split at run
        · rename_i hz
          have hh : b=0 := by simpa using hz
          subst b
          rw [ih _ _ _ _ run]
          simp [mask_empty A nz,Nat.add_assoc]
        · split at run
          · rename_i hh
            obtain ⟨hp,hb⟩ := Bool.and_eq_true_iff.mp hh
            rw [ih _ _ _ _ run]
            simpa only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,
              branch_sum h (of_decide_eq_true hp) hb]
          · contradiction

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem stream_value {N : ℕ} {A : Finset ℕ} {rs : ℕ → List ℕ} (nz : 0 ∉ A)
    (h : ValidRows N A rs) (c : StreamCert) (check : ∀ i < c.size, streamOK c rs N i = true) :
    ∀ i < c.size, c.value i = maskCount A (c.board i) := by
  suffices ht : ∀ b i, i < c.size → c.board i=b → c.value i=maskCount A (c.board i) from fun i hi => ht _ i hi rfl
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro i hi hb
    have hh := check i hi
    simp only [streamOK,beq_iff_eq] at hh
    have hs := streamRun_sound nz h c (c.board i) (fun j hj hjb => ih _ (hb ▸ hjb) j hj rfl) _ _ _ _ _ hh
    simpa using hs

end SphinxSeed.BitStream

namespace SphinxSeed
open Finset KnechtCover KnechtGeometry OMA.S_oeis_a366704

def swapE : Point ↪ Point := (Equiv.prodComm ℤ ℤ).toEmbedding

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem swap_involution (p : Point) : swapE (swapE p) = p := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem swap_pose (g : Pose) : ∃ h : Pose, ∀ p : Point, orient h p = swapE (orient g p) := by
  obtain ⟨i,b⟩ := g
  refine ⟨(⟨(6-i.val)%6,Nat.mod_lt _ (by decide)⟩,!b),?_⟩
  intro p
  fin_cases i <;> cases b <;> ext <;> simp [swapE,orient,turn,Function.iterate_succ_apply']

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem swap_tile (g : Pose) (d : Point) : ∃ h e, (tile g d).map swapE = tile h e := by
  obtain ⟨h,hh⟩ := swap_pose g
  refine ⟨h,swapE d,?_⟩
  rw [Finset.map_eq_image, tile,Finset.image_image]
  apply Finset.image_congr
  intro p _
  ext <;> simp [move,hh,swapE]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem swap_frame_mem (n : ℕ) (p : Point) : swapE p ∈ frame n ↔ p ∈ frame n := by
  rw [mem_frame_iff,mem_frame_iff]
  dsimp [swapE]
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem swap_frame (n : ℕ) : (frame n).map swapE = frame n := by
  ext p
  constructor
  · rintro hp
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    exact (swap_frame_mem n q).mpr hq
  · intro hp; exact mem_map.mpr ⟨swapE p,(swap_frame_mem n p).mpr hp,rfl⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem swap_placements (n : ℕ) : (placements n).image (Finset.map swapE) = placements n := by
  have hmap {t} (h : t ∈ placements n) : t.map swapE ∈ placements n := by
    obtain ⟨hs,g,d,rfl⟩ := (mem_placements_iff n _).mp h
    obtain ⟨j,q,hj⟩ := swap_tile g d
    apply (mem_placements_iff n _).mpr
    refine ⟨?_,j,q,hj⟩
    intro p hp
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hp
    exact (swap_frame_mem n v).mpr (hs hv)
  ext t
  constructor
  · rintro ht; obtain ⟨q,hq,rfl⟩ := mem_image.mp ht; exact hmap hq
  · intro ht
    refine mem_image.mpr ⟨t.map swapE,hmap ht,?_⟩
    rw [map_map,show swapE.trans swapE = Function.Embedding.refl Point from rfl,Finset.map_refl]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem flip_residual (n : ℕ) (T : Finset Point) :
    (family (placements n) (frame n \ T.map swapE)).card =
      (family (placements n) (frame n \ T)).card := by
  have hf := family_image swapE (placements n) (frame n \ T)
  rwa [swap_placements, Finset.map_sdiff, swap_frame] at hf

def origin0 : Finset Point := {(1,1),(1,4),(2,2),(4,1),(5,2),(7,1)}
def origin1 : Finset Point := {(1,1),(2,2),(4,1),(4,4),(5,2),(7,1)}

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem visible :
    ∀ T ∈ around (1,1), ∀ p ∈ T, p.1 ≤ 7 ∧ p.2 ≤ 7 ∧ p.1%3=p.2%3 ∧ p.1%3≠0 := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem finite_origin :
    ((around (1,1)).filter fun T => ∀ p ∈ T, 0≤p.1 ∧ 0≤p.2) =
      {origin0, origin0.map swapE, origin1, origin1.map swapE} := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem origin_placements (n : ℕ) :
    ((placements n).filter fun T => (1,1)∈T ∧ T⊆frame n) =
      {origin0, origin0.map swapE, origin1, origin1.map swapE} := by
  rw [←finite_origin]
  ext T
  simp only [mem_filter,around_iff,mem_placements_iff]
  constructor
  · rintro ⟨⟨hs,g,d,rfl⟩,hp,_⟩
    exact ⟨⟨hp,g,d,rfl⟩,fun q hq => ⟨((mem_frame_iff n _).mp (hs hq)).1,
      ((mem_frame_iff n _).mp (hs hq)).2.1⟩⟩
  · rintro ⟨⟨hp,g,d,rfl⟩,hv⟩
    have hs : tile g d ⊆ frame n := by
      intro p hq
      obtain ⟨hx,hy,hm,hz⟩ := visible _ (around_iff.mpr ⟨hp,g,d,rfl⟩) _ hq
      obtain ⟨px,py⟩ := hv _ hq
      apply (mem_frame_iff n _).mpr
      exact ⟨px,py,hm,hz,by omega,Or.inl (by omega)⟩
    exact ⟨⟨hs,g,d,rfl⟩,hp,hs⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_pair (n : ℕ) (a b : Bool) :
    OMA.S_oeis_a366704.a n =
      2*((family (placements n) (frame n \ (if a then origin0.map swapE else origin0))).card +
        (family (placements n) (frame n \ (if b then origin1.map swapE else origin1))).card) := by
  have hp : ((1,1):Point) ∈ frame n := (mem_frame_iff n _).mpr ⟨by decide,by decide,by decide,by decide,by dsimp; omega,Or.inl (by decide)⟩
  rw [source_count,count_first _ _ _ hp,origin_placements]
  have h₁ : origin0 ∉ ({origin0.map swapE, origin1, origin1.map swapE} : Finset _) := by decide +kernel
  have h₂ : origin0.map swapE ∉ ({origin1, origin1.map swapE} : Finset _) := by decide +kernel
  have h₃ : origin1 ∉ ({origin1.map swapE} : Finset _) := by decide +kernel
  simp only [sum_insert h₁,sum_insert h₂,sum_insert h₃,sum_singleton,flip_residual]
  cases a <;> cases b <;> simp only [Bool.false_eq_true,if_false,if_true,flip_residual] <;> omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem residual_mask {n : ℕ} {P : Array Point} {idx : Point → ℕ} (hc : ScanFrame n P idx)
    {T : Finset Point} (ht : T ⊆ frame n) :
    (family (placements n) (frame n \ T)).card =
      maskCount ((placements n).image fun t => encode (t.map (lookupEmbed P idx)))
        ((2^P.size-1) ^^^ encode (T.map (lookupEmbed P idx))) := by
  let f := lookupEmbed P idx
  have hfull : support (2^P.size-1) = (frame n).map f := by rw [←encode_range,support_encode,mapped_frame hc]
  have hs : ((2^P.size-1) &&& encode (T.map f)) = encode (T.map f) := by
    apply subset_mask.mp
    rw [support_encode,hfull]
    exact map_subset_map.mpr ht
  rw [maskCount,erase_mask hs,hfull,support_encode,← Finset.map_sdiff,Finset.image_image]
  simp only [Function.comp_def,support_encode]
  exact (family_image f _ _).symm

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem origin_subset (n : ℕ) (s : Finset Point) (h : s∈({origin0,origin0.map swapE,
      origin1,origin1.map swapE} : Finset (Finset Point))) : s⊆frame n := by
  rw [←origin_placements n] at h
  exact (mem_filter.mp h).2.2
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem actual_pair {n : ℕ} {P : Array Point} {idx : Point → ℕ} {rows : ℕ → List ℕ}
    (hc : ScanFrame n P idx) (hg : ∀ i < P.size, checkAll n P idx rows i = true)
    (c : BitStream.StreamCert) (check : ∀ i < c.size, BitStream.streamOK c rows P.size i = true)
    (s t : Bool) (i₀ i₁ : ℕ) (hi₀ : i₀ < c.size) (hi₁ : i₁ < c.size)
    (h₀ : c.board i₀ = ((2^P.size-1) ^^^ encode ((if s then origin0.map swapE else origin0).map
      (lookupEmbed P idx))))
    (h₁ : c.board i₁ = ((2^P.size-1) ^^^ encode ((if t then origin1.map swapE else origin1).map
      (lookupEmbed P idx)))) : a n = 2*(c.value i₀+c.value i₁) := by
  let f := lookupEmbed P idx
  have hn : 0 ∉ (placements n).image (fun T => encode (T.map f)) := by
    intro hz
    obtain ⟨T,hT,he⟩ := mem_image.mp hz
    obtain ⟨_,g,d,rfl⟩ := (mem_placements_iff ..).mp hT
    have ha : f (move g d (1,1)) ∈ support (encode ((tile g d).map f)) := by
      rw [support_encode]; exact mem_map.mpr ⟨_,anchor_mem _ _,rfl⟩
    simp [he] at ha
  have H := BitStream.stream_value hn (rows_from_geometry hc hg) c check
  have a₀ : (if s then origin0.map swapE else origin0) ⊆ frame n :=
    origin_subset n _ (by cases s <;> simp)
  have a₁ : (if t then origin1.map swapE else origin1) ⊆ frame n :=
    origin_subset n _ (by cases t <;> simp)
  rw [root_pair n s t,residual_mask hc a₀,residual_mask hc a₁,←h₀,←h₁,H i₀ hi₀,H i₁ hi₁]

end SphinxSeed

namespace SphinxSeed

/-- Incidence rows are in increasing bitmask order. A placement greater than
the remaining-board mask contains a deleted cell. -/
def shortBranches (b : ℕ) : List ℕ → List ℕ
  | [] => []
  | t :: ts => if b < t then [] else
      if b &&& t == t then (b ^^^ t) :: shortBranches b ts else shortBranches b ts

theorem shortBranches_eq (b : ℕ) (ts : List ℕ) (h : ts.Pairwise (· ≤ ·)) :
    shortBranches b ts = branches ts b := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have he := List.pairwise_cons.mp h
    by_cases hbt : b < t
    · have none : ∀ a ∈ t::ts, ¬ (b &&& a == a) = true := by
        intro a ha
        have hb : b<a := by
          rcases List.mem_cons.mp ha with heq|hh
          · simpa [heq] using hbt
          · exact hbt.trans_le (he.1 _ hh)
        have hh : b &&& a ≤ b := Nat.and_le_left
        simpa using (ne_of_lt (lt_of_le_of_lt hh hb))
      have hl : (t::ts).filter (fun a => b &&& a == a) = [] := List.filter_eq_nil_iff.mpr none
      rw [shortBranches,if_pos hbt,branches,hl]; rfl
    · by_cases hh : b &&& t == t <;> simp [shortBranches,hbt,branches,hh,ih he.2,branches]

end SphinxSeed
namespace SphinxSeed.BitStream
open SphinxSeed
def fastRun (c : StreamCert) (rows : ℕ → List ℕ) (N root : ℕ) :
    ℕ → ℕ → List ℕ → ℕ → Option ℕ
  | 0, _, [], z => some z
  | 0, _, _::_, _ => none
  | _+1, _, [], _ => none
  | k+1, j, b::bs, z =>
    let t := (c.decode j).1
    let next := (c.decode j).2
    if t ≥ N then
      let i := t-N
      if i < c.size && c.board i == b && b < root then
        fastRun c rows N root k next bs (z+c.value i)
      else none
    else if b == 0 then fastRun c rows N root k next bs (z+1)
    else
      let p := b.log2-t
      if p < N && b.testBit p then
        fastRun c rows N root k next (shortBranches b (rows p) ++ bs) z
      else none

def fastOK (c : StreamCert) (rows : ℕ → List ℕ) (N i : ℕ) : Bool :=
  fastRun c rows N (c.board i) (c.length i) (c.start i) [c.board i] 0 == some (c.value i)


theorem fastRun_eq (c : StreamCert) (rs : ℕ → List ℕ) (N root : ℕ)
    (hr : ∀ i < N, (rs i).Pairwise (· ≤ ·)) (k j : ℕ) (bs : List ℕ) (z : ℕ) :
    fastRun c rs N root k j bs z = streamRun c rs N root k j bs z := by
  induction k generalizing j bs z with
  | zero => cases bs <;> rfl
  | succ k ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [fastRun,streamRun]
      split
      · split <;> simp only [ih]
      · split
        · exact ih _ _ _
        · split
          · rename_i h
            have hp := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
            rw [shortBranches_eq _ _ (hr _ hp), ih]
          · rfl

theorem fastOK_eq (c : StreamCert) (rs : ℕ → List ℕ) (N i : ℕ)
    (hr : ∀ j < N, (rs j).Pairwise (· ≤ ·)) :
    fastOK c rs N i = streamOK c rs N i := by
  rw [fastOK,streamOK,fastRun_eq _ _ _ _ hr]
end SphinxSeed.BitStream
namespace SphinxSeed
open KnechtGeometry OMA.S_oeis_a366704 BitStream

def geometryCheck (n : ℕ) (P : Array Point) (idx : Point → ℕ) (rs : ℕ → List ℕ) (i : ℕ) : Bool :=
  let p := P[i]?.getD (0,0)
  let computed := (phase (p.1%3)).filterMap (maskFast n idx p)
  decide ((rs i).IsChain (· < ·)) && (computed == rs i)

theorem check_implies {n : ℕ} {P : Array Point} {idx : Point → ℕ} {rs : ℕ → List ℕ} {i : ℕ}
    (h : geometryCheck n P idx rs i = true) :
    checkAll n P idx rs i = true ∧ (rs i).Pairwise (· ≤ ·) := by
  simp only [geometryCheck,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at h
  have pw := List.isChain_iff_pairwise.mp h.1
  rw [checkAll,h.2]
  simp only [List.all_eq_true,List.contains_iff_mem,Bool.and_eq_true_iff,decide_eq_true_eq]
  exact ⟨⟨⟨pw.nodup, fun _ h => h⟩, fun _ h => h⟩,pw.imp (fun h => h.le)⟩

theorem toOld {n : ℕ} {P : Array Point} {idx : Point → ℕ} {rs : ℕ → List ℕ}
    (h : ∀ i < P.size, geometryCheck n P idx rs i = true) :
    ∀ i < P.size, checkAll n P idx rs i = true := fun i hi => (check_implies (h i hi)).1

theorem toRun {n : ℕ} {P : Array Point} {idx : Point → ℕ} {rs : ℕ → List ℕ}
    (h : ∀ i < P.size, geometryCheck n P idx rs i = true) (c : StreamCert)
    (f : ∀ i < c.size, fastOK c rs P.size i = true) :
    ∀ i < c.size, streamOK c rs P.size i = true := by
  intro i hi
  rw [←fastOK_eq c rs P.size i (fun j hj => (check_implies (h j hj)).2)]
  exact f i hi
end SphinxSeed
namespace KnechtHalfDictionary
open SphinxSeed SphinxSeed.BitStream OMA.S_oeis_a366704 KnechtCover
def protoB0 (k : Nat) : Nat := (if k < 4 then (if k < 2 then (if k < 1 then 0x2930800000000133040000000008cc200000000046250000000002198800000000108b4000000000833200000000038c10000000001c308000000000b1840000000004632000000000218d00000000010c38000000000831c0000000001cc20000000000e3100000000005b080000000002364000000000118e000000000086700000000002668000000000132c000000000089e00000000003990000000000133800000000008dc00000000003e2000000000013d0000000000076800000000002dc000000000013e000000000003f else 0x818608000000040618400000001c0c0200000000e030100000000460c08000000021830400000001060c2000000008183100000000406038000000020181c00000000b108200000000488c10000000021844800000001062240000000082132000000004108d000000001c180800000000e0604000000004630200000000218c10000000010630800000000818c40000000040c0e00000000203070000000009860800000000430c40000000020c32000000000e181000000000706080000000020c1c000000001030e0000000007221) else (if k < 3 then 0xe00c0080000007003004000000200600e00000010018070000000700c00800000038030040000001060c02000000081830100000004060c080000002018304000000100600e000000080180700000003806008000000130820400000008c410200000004421810000000221060800000010c0c04000000083042200000004181810000000206108800000010303040000000810462000000040821900000002030308000000100601c000000070180200000003806010000000100c038000000080301c00000002186020000000106181 else 0xe00300080000040c030040000020300c0200000100c030100000080300c08000004003001c000001c00c002000000800c00700000038018008000001c0060040000008c102020000004308101000000210418080000010820604000000818180200000040c082100000020304108000001018180400000080810c20000004040831000000201818080000010060604000000800c00e00000040030070000001c018008000000e0060040000004180c02000000206030100000010180c080000008060304000000400c00e0000002003007)) else (if k < 6 then (if k < 5 then 0x2008040c08000100402030400008018030020000400c00c010000200300c00800010018030040000800c00c020000400300c010000100600600800008018018040000201806002000010060180100000801806008000040060180400001018030020000080600c01000004018060080000200c018040000100300c0200000801803010000021810100800001060808040000082040c020000041020301000002030102080000100c08104000008040418200000402020610000010180c00800000806030040000040180c020000020060301 else 0x200401018080010020080604000800c00c002000400600180100020018018008001000c003004000401800c00200020060060010001003001800800080180060040004006006002000200300180100010018006008000401800c004000200600300200010018018010000800c0060080004003003004000100600c00200008018030010000400c00c0080002003006004000100180180200004180804010000206040200800010202030040000810100c02000040300808100002018018008000100602020400008030060020000401801801) else (if k < 7 then 0x100080100600808004008018040200c0080100201003004008010080100200c0080400801003004010060040080200801802004010040080100600802004008018040080c01002002004030080100100201004018008010080200600400801801004020040060080201002002004030080100100200c0400401801004020020060080201001002004030080080100200c04002003000c002001000c003001000400c0030008002003000c004000818040100200040602008010002020100c00800101008030040008030040202000400c020101 else (if k < 8 then 0x4018008008008200c004002004100300200200208018010008010400c00400400820060010020041002002006002080100100180104008008006008200300200200410018008010020800800801801040040040060082002001006004100100080180204030020020010200c0100100081004008018004080200400600204006004008010200180200400810008010060040800400801802020180100100101006008008008080200400c004040100200300202006002004010100180100200808008008030040400400400c020200180200401 else 0x800c002001000c0030010008006001000800c0030008004003001400c002001000a0030010008005001000800c002800800400300120030008004009000c00400200480040020030024002001000c01100600200100088018010008004400c002001002200400400600110020020018008800c00400200440040020030022002001000c01080180080080084006004004004200300080100210010010030010800800800c008400300100200420010008030021000800400c01))))
def protoWord (k : Nat) : Nat := protoB0 k
def proto (i : Nat) := ((protoWord (i/32)) >>> ((i%32)*53)) &&& 9007199254740991
def startsB0 (k : Nat) : Nat := (if k < 6 then (if k < 3 then (if k < 1 then 0x8ac02094079e01cd4070081b4e069f018d805c5814fa04ce012840474010fe03d680d9802fd00b22029b8099c01fe0069001770052801158032a00a1401d1004b000b4000f00000 else (if k < 2 then 0x14eb05208141184e48131a04ae212408470411508448e10f684308105903fa20f6903bc40e71837aa0d81835340d20033ae0c82830480b9282c2e0a848285009e7026e8098582472 else 0x203dc7edb1f5547c651eb7c78ff1dd6c76891d93475211cee4719d1be046d831ae8c6ab31a2d466f3198fc65c719488637e186f05fa0176105bfe16c38598815ea05604154c8547e)) else (if k < 4 then 0x2c808b0402b908ac262a828a84829e50a6e029838a46a28aa0a0aa27b289ccc26ac0990c260e8978625ad0951024d38915023dc08dea230288a0c22128879621c788679213548313 else (if k < 5 then 0x3663cd8bd35e44d6ec358e0d56634f08d25a34698d0f234080ce7c332e8cb1632910c990322f8c71a31560c33c305e8c0c630048bf402f670bbda2e6f8b7a22d7f8b52c2d1e0b3a6 else 0x40560ff783f6d8fd023f138fb7c3e760f8163d860f4383cd20f2763c3fcef1f3b5ececc73afd4ea513a23ce6af3942ce39438b80e20e381a8dea837320dc5037050db6036aecda43))) else (if k < 9 then (if k < 7 then 0x4b5292cd24b0b52a894a31d26ab4923d231848919217447e511dd2474791ce246ed91a4e460c91616450611238445210fa4438010d2e432d90c11429b508ab41a3d047340bf1022a else (if k < 8 then 0x56a9159d2560b9566c552a953f654c91518053ef94dde534a94c5852ad148f251c49456e50fdd4217500653e574f68d3cef4f0753a794e2dd36b94d36533e94cc5d31a04bf012e1c else 0x60b1d81f5605057f7f5f6f57d095f1557b835e77d781d5d87d743f5cd7972aa5c72570255ba056dcd5b3ed6b575a65567b559845653f5922d63d758c15616157e7d5ddd570e55b58)) else (if k < 11 then (if k < 10 then 0x6c481b03f6be2daeaa6b419ab626aba9aa456a285a6df6930da2a7684c1a05e67ea99de8670999b726691998de65b0994a664aa190c863fd98e52632b98bdc628e1887661969843e else 0x771b5daab763a5d83575d8dd5bf74ff5d23b7461dd0b573c45cd4f72e35c9e972421c85471e09c5de71071c23c70261bfc66fc49be406f181ba9e6e7a9b9366e191b6c06d3f9b300) else (if k < 12 then 0x82a2a08e681c920562812ba03dc808e200767fa59fcf27f081fa7c7e2e9f6bc7d371f3fb7cd1df12b7bc3ded987b319eac87a3a1e80779d4de5af78fb5e20d781a5df9777b8dde11 else 0x20b5c))))
def startsWord (k : Nat) : Nat := startsB0 k
def starts (i : Nat) := ((startsWord (i/32)) >>> ((i%32)*18)) &&& 262143
def sizeB0 (k : Nat) : Nat := (if k < 6 then (if k < 3 then (if k < 1 then 0x7a491c38c39c7a478c30e71e70e30e71830c3942cc2c8204 else (if k < 2 then 0x39c7a281a82278c30e71e8a08a470e30e71e8a491e30c39c else 0x9246906a070e11462492281089e3082dc7a491a41a81c38c)) else (if k < 4 then 0x71e8a491e30c39c7a282291c38c39c7a281a82278c20b71e else (if k < 5 then 0x30e50b30e71830c39c79c38c39c7a478c30e71e92470e30e else 0x3a078c30e71e8a040e66070c39c7a071930e71e80810c2c8))) else (if k < 9 then (if k < 7 then 0x3882dc7a491938e81e3045189248a041c70e20b71e92464e else (if k < 8 then 0x30e71e78c39c7a030e71e81c66089e30c39c7a281039981c else 0x64e31e78c30e71e8a03cc3dc70c39c7a070e30c39c79e70f)) else (if k < 11 then (if k < 10 then 0x80f30f71c20b71e92464e31e78c5189248a039c70e71e924 else 0x71e78c39c79e30e71e79c3cc39c7a070e30e81e30c39c7a2) else (if k < 12 then 0x39c79e30e71e81c39c7a280f3249193a280f31c7a070e30e else 0xc))))
def sizeWord (k : Nat) : Nat := sizeB0 k
def size (i : Nat) := ((sizeWord (i/32)) >>> ((i%32)*6)) &&& 63
def rowBitsB0 (k : Nat) : Nat := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x71886101c1830504030e150c38106820406010c0810280018402006020cc318860c1828205430406010c0810280048033146228545070a1a0810282c20086040806100800000321060205040e041a0816100430204030804000001986310c2a1820300860a0012000000e041a081610102048003080400000050009000400000 else 0xc037926c247049206268a49142448946130a19186410c0206101b142028206060814080c283830a821c00340020138146d2872505ca0614330c6218203008604081400240268e491c4c386c71886101c2a181850706080c16000c0258c48184a30cc3188619182a18206060806141c18203058003009a39247130e321060206c) else (if k < 3 then 0x6803610701cda3884c1c10391c2e3864519020c1c3620cc018800814e049b491c922b2492205c913080c1c36204040a800800de41b081c104d109220a881308102024303070d8810102a0020038146d2872512c6240c2b2892285ca0912251818509851986310c32303080d8a101410303040a0406141c185410e00080c10082 else 0x85c7081012184a183070d8826086600404080415010c6a10d239a6c24e041b481f1a21347048e480b9a2a2442592c42408123056405c80812121c4a203080d8a260c6608c41080608101810500439c85389471bc936123f38da408ce109a38242470e48268a49142e406461904300818406c5198210141030185070615043800)) else (if k < 6 then (if k < 5 then 0x4884b2588381c2460ac81c8c4d0c92184090b8c19106400c0052249f48c690b9210a4701cda385c7060e1b106600c404396852c9458fcb368a232c7228489158a17144c00400431484288e51c05368a3e2872285ca1090122456285c5130010010e6a14d251a6f20d840fcd368e23344260e08091a391c9a212441510122c563 else 0x82884f1f9423282e588491c0a12285630e44268249042e204050906250148927d231a4863108615d242962e4850891cc10a44a2ce039b471f1821407e588cb0b982a2042512c31c0c480c2458ac71c8a4d082e384080b8a0c1c3620982198031014492792312484350e6214c142447349460f8d378e6c1c4288fcc1198173454) else (if k < 7 then 0x486a7cd319a57350a30b8d250c212c7e308c61c801701446278c311887190a3158c250c2330505084b1f8c231872005c052209f40c68218a421457410a48b90141e47284281289380a6d147c5084e1f9223242e508481c0812245628e43268017142e1898051209e40c48210b43948528ac80a1023964a284680f8b141c6f14d else 0xc5cb15901b2886250848a152b9e2e3c4680f8b141c6f148e4884f1f944a20e021b440b9623202e48a85108e4b00701920060acbf58f8b288f4f1e6b593e70f161b2a623c50b18ce439285245c70f8a37886c104270fc9380623242e50489158a390c9a012404f18a42d3e58d923118632c5c58f873782212c7e31c003680171d))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x4cc4698cc172656346c8a186420c2848ae60b8c119a282c8e3084c1f8e4a14e009b41118a17184220e0060acbf58f8b288f4f1e6b593e70f161b2a623c50b18ce43928524ac78a142b9c2e384678f8a141a6f108e41b04109c3f249439c03119217284638489158a390c9a01240602cbe58f6b2790521e9f3cd4b0d963120633 else 0x42d3e58b8b10963f18e001b40609ebf3cf879acf4f8e3c3cc638a0d2b8e2e1c94008c0601cbe38f6729074f8e6a38c638b8e1b182834ae38b8725002301829afd33e26a2313c61ad34f963c4c6c9188c1426632d0e321462b182844ae58b8b119828288e2884b1f8c4a10e0008c611883901809af933da69e3548627cc352636) else (if k < 11 then 0xc0497c9205a5fa2446884c9ed21b347c45485a7cb35243660d688f11172456306c821853114841450895cb319287105c588cc1712212c7e3128438006d01a0d339a4634be4d8292fd221347b4cf891a9351169e2c6cc9ad21e242e4cac68d91430c622c50915cc319487150a288cd17143e18de01b0068b4cf691cd111a1b34a else 0x2446884c9ed21b347c45485a7cb35243660d688f11172456306c821853114841450895cb319287105c588cc1712212c7e3128438006d01a0d339a4634be4d8292fd240344268f699f121e346a4c84c288b4f163664d690f12172656346c8a18631162848ae618ca438a85144668b8a11963e185049bc023886c01a2d33da4734)) else (if k < 14 then (if k < 13 then 0x1c363cd640f0831802e019ab32d6472cc0397c720565f9a445884a9ece1b2c7c35483a7c7351c3650d668f0d171c3630c430a0d2b8e63150e00b87170a4a0198b3296462cbe3d8272fce402c4258f679f0e1e2c6a3c84a28874f0e3654d670f0e171e3634c438a0e2b9063190e0a141170c231c50291c04734c0497c9205a5fa else 0x71a561c6c5a180310a8401c8f389e4e3cd0559caa4de67a85a78a8ea315213c8e51826afcd22286a3944327861b286b354828f0d171c2834ae398c5438085019c8344f679e5461188238f221e6a254408d8f3590a4013e00b8966a2cb451c8a0515f904444f840d8f35903c20c600b806620ca4118830485f908040f840f1021) else (if k < 15 then 0x1b168600c42a100713cd0559caa4de67a85a78a8ea315213c8e51826afcd402a427102a11141e2a6a38849a8863d989e186ca1acd3e16a4147868b8e1e162834ae398c543808501c6f385e4cbcce59a2ab3d5493c547918b2395223c8058a8e300d5f1a427502a91151e2c6a3c84a28873d9a3654d671f0c520c9f185c78f0c1 else 0x752029f047838b881b0c6201c6f37de4bbccc5594a969e2a3a8c5484f2394609abf3500a909c40a8445078a9a8e2126a218f6627861b286b34f85a9051e1a2e387858a0d2b8e63150e021404b3cca5924f151e462c8e5488f20162a38c0357c6909d40aa445478b1a8f2128a21cf668d95359c7c3148327c6171e3c305c69587)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x93e003c01c0937924b24cd25964a35247124448a88109140924424f800f0071b2df652ecb31065208f6596796992a308c4084ca38f6090bf210081097409e443c788108e3d8e363cd641f0652003c2078318c07032de652ccb29166a0cb411ac951946228e4088ca0112a2ec0217c4109840a04440788908f3d903640d649f0 else 0x102a2cc01d1872f87212e813d1c6b046221e3c408868d8f35907c1948027c07b44f3895f138597230e260c1126594e309265a07b38f2a429360b4c11194022545d804230f213081411c730475f8e3c448871a8851009e01f713d2258c46688a91344f679e443c6c79ac852009f01c69b7d34ba68f4d96496934712424502491) else (if k < 19 then 0x969722308040a8b3007461cbe1c84ba04f471ac1188878f10221a363cd641f0652009f01ed13ce271309a88bb125992d449264c10340f671e548526c169822328044a8bb008461e4261028238e608ebf1c788910e1e1e6a20846a8803d8c9e01f713d2271b0e1613b1389730429960a912717689ecf3d24c152049ae5a5c88c2 else 0xc26e26fae5f88bb0a5982344975d9a7b2cf46b05a5c88c20102a2cc01d1872f87212e813d1c6b046221e3c408868d8f35907c1948027c07ac4f1895d1379971b0df60bb125994bb08d64bb0330f651e5a6088ca0112a2ec021187909840a08e39823afc71e2244387879a88211aa200f6327805844e25cbb0a5984930548126b)) else (if k < 22 then (if k < 21 then 0xa9119347945a291c011007d38f27160e38126f249b71be897dc2eb696488ce25d16692cb251a9119a47a25a44889151046104245024a387608044248839f007ab8f1715ce379371a4df4930e175c4b269748a6e23532eb4cc25944919b47a45a4888995114612424902523886082bf048840f09210e7b01f513ca25844e061bc else 0x888a0092a1ec001183af807fccf9996f33d9b79b6ac99e8d1de634caaf6cbb32c5a7222e244ccd24926810ce20a8d24d1688e5a44889109140928e1d8202fc079a8fb4de899a5e57a8b14ccc9a48b6802544d26534406780442df4abc95582a9b55be517d54b94464d1e5168a47004401eaa3c545728e329be526144b945350b) else (if k < 23 then 0x1e2e1a265738b06d1a9975a66129644889969022228024a87b000460ebe01ff33d9b79b6f469c48a69b2ec89d68b4da4923032d02132833882a349345387b4472d224448b47909140928e1d8202fc07eccf8996933cdc7db6f46d55317e64d386991c68b8512eca9d6cb4e24933034d025328951b49a49c41a2433c822265a40 else 0x48b47909140928e1d8202fc07e4cf7996733c5c7d36f26d5331a265738b06cbd3261c3448e045bc897254db65f6ca6e23532eb4cc252c8919b47a497419a432c822265a40888a0092a1ec001183af807f4cf8996d33d5b78b6ab98ed31a2557365c9960d38d16fa28d48bacb3084b20ca20b4891122d1e4245024a3876080bf0))) else (if k < 28 then (if k < 26 then (if k < 25 then 0xd492c49193479497219a0168a2d108e01f8fbddf59bef155f4a3c9454be687d5caac142f3e9854d0eb80a6f145c7936a17d429aa5d4d2c51194479697259a0b2c12d124428a8423007f4cf8996d33d5b78b6ab99e4d1da6344aae6cb932c1a71a2df4530d97244db45f68a6da3522eb2cc212c8328823348f452e7b3472d2244 else 0x5da558f1dde2fbe9a54d2eb8ca57a65d793aa2c527212e224b4a99924914d0019c03a2a7354b2a8ef5176a7da6f44ccc995134994d1019e02ad77916b02cb8aa6cb2f969700b403e8b7916a959605979634285c5536597cb4b805a01fcfbe1f5b3ef551e2a2adf7926767cd0f2b942e3eb04dc6537ca4c285c7536997d329a85) else (if k < 27 then 0x253551a517516600962194039ea72d4b1a9fef276a2fd469a1ec9bcd371125a4d2451811680099219c03a2a7354b2a9faf3e1e50d4f974ef51a695a3cb775f69bd13553c5da158e9ddd2fbc9a50d2e38c957a4e124baea75358a2e420b4a19912a26932938434406780e7a9cb52c6a7c3eff79f2f1a6a5a3eb77954fbd9379a6 else 0x925354be914d346945d4598025886500f0a5dd4ae697e3cf7795b4be1d3cd278a166f18695b3afa4de49aa5e55ba7674bcf26143438e0255c937892e3a9b4d608b8c82fa653508c9a3ca4b90cd019603be976d2b7a5eefbf9e7c3caca4f14acdf5b3c67a552fbd5378a6ab78ecf179f4c2a6875c052b932e3c9b5160938c96f9)) else (if k < 30 then (if k < 29 then 0xf825f28a6597494b00f0a5dd4ae697e3cf7795b4be1d3cd278a166f18695b3afa4de49aa5e30ceab74ece979e4c286871c04ab926f125c75369ac1171905f4ca6a17d123268f292e433406580efa5db4ade97bbefe79f0f2b293c52b37d6cf19e954be789dea9bc5330d0ab78ecf179f4c2a6875c052b932e3c9b5160938c96f else 0x79945d8158abec93baa5f58baaa74b5892e401c403958742ee65cc31ac58592e775d546bd812eaeac31f603d002f9a61595662c002f80ad85f0a98615b2afa2de45aa5630beab54eca97963428ae28b8aa6cb5812e300be597c94b80fe59f0b2b215b2c678552b9e1f7a96f12cc302ad63b2c5e5cd0aab8b2e2c9b3160538c16) else (if k < 31 then 0x33da61b1630956d5940ff553b0956b50c07780bf09a5f7b14b451e652dd37d92774dc40352d695aa0b5cb13a21734294b4c36ac6259425bb53b1186b7eaaf854ab628613bc25f88d303d8b5a2ab751f653d0a3ba85f553459a537180af25c20356d69daa3b5cf0b9614adae680cf6986c58c255b56503fd57caa778154b3d8a else 0x603cc0678552b9e1f7a96b354c302ad65b28fa29e4517973b285e553059a137000ae25bc0356d69daa3b5df03b604ada67b4c362de02adafe55f0aab202ad6678152b3d4a7894ab54eca97962e2a9b2d604b8c06f80d489a51282276ac9488c312dd62dc4ac58c30156133aca931ea02acb2f18d5b5a76a8ed73c2e5852b6b9a)))))
def rowBitsB32 (k : Nat) : Nat := (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 0xe1f7a96b354c302ad65b28fa29e4517973b285e553059a137000ae25bc0356d69daa3b5df03b604adaee7ccf6986c5bc055b572fbf957c2aac80ab5ab5f3cbe678152b1e1e7a94b351e25185f55aab64df449d952f2c764cb8aa6cb5812e301be0352d695aa0b5db0bc20774094b4c36ade15cc05bb5590986b7e2af754ab62b else 0xba17732e775cbabab0c7d80f400ab12b5630acab316c53e803b14b000ab1ab5730aeab356c5be817902762cbc61a0a570095b5dcf956d5cbefe55f0aab202ad6ad7cf2f99e054ac7879ea52cd47894617d56aad937d127654bcb1d932e2a9b2d604b8c06f80f081dd0252d5cc05bb5590986b7e2af754ab62b603cc0678552b9) else (if k < 35 then 0x7b0ef48ded48da51a0ef69c45bbcab7282321dea389d0bb9974a4643b52b119e22dc69d60c30bf4b58acf82cab12857592aff28eeb97d83baab729f603d00625ec2bd217b4a46ac6d38cab7a82451c69491cebb95721dc958ccf196e44eb26189fa62c572ac6a16164b3fcb7c965f64eeb2a8c7b00f3018b7b0ef48de5bbc877 else 0xeb156356aefe2df0599d833aca931ea03c4062cac395232b51969328395a6c16e52ac8a064872a8d84a32438d2ac19d82db2ac34c2bac4c2ab0b22dfe019cd3b96ab09897b0af485ed291ab1b4e3415e55bd41228e322de9490ab6b9d772ae43b92b199e32dc8ac60c312c572ac6b259fe599d83bac5f5cd2abd805a14f3018b)) else (if k < 38 then (if k < 37 then 0x5abae557f16f82ccec1e5533aca930f0a3d405994f1018b7b0ef48ded48da51a0ef69c45bbcab7282321dea389e0b3b964a4643b52b119e22dc6ac5cc30bf0b5baaf72cab12b567f147958ceb98565598b629f403c80625ec2bd217b4a46ac6d38d057956f5048a38c8b7a5242adaef59dab10ee4ac6678cb722b1830c4fc316 else 0x972a3f8a3ca861595662d8a7d00f20087725632ac6ad5d72abf8b7c167954ceb2a4c3c28f5016653c4041ded388877a8e2782cee5929190ed4ac46788b71ab1730c2fc2d6eabdcb2ac4ad5972a3f8a3cac675cf2a18565598b629f403c806ac6d38d057a8e322de9490ab6bbd676ac43b92b199e32dc8ac60c313f0c5bac558d) else (if k < 39 then 0x61a4c0dee41c85b908b2a51a2ac6e73540c10e44ab2a35dd06398c2db4675cb6c274d30acfd01625be00545ea6bcfd7b124614871bd871916f21dc90906f7a4636ab0d360b71a5197398e530871a55874166760b6c9558509ab22dfe03e406132c56186c10e348329160b6c250e738243612a6ba0073005b38876a5622ac4ad5 else 0x268871350d691a378d06c96d922b4943caac3bc1501a43652a728cc2d9e6730b66ab013096b101517a9af3f5ec4918521c6f61c645bc87724241bde918daac34d8414837b507196e322c89464ab139cc502ee530871a55851ace82ccec16d933ac5561645bfc053dea5bcfb7b0a562c8c390dd790ef484a91907b7a0a521dad4))) else (if k < 44 then (if k < 42 then (if k < 41 then 0xd461a4c0dee41c85b908b2a51a2ac6ef3140c10e44ab2a35de05bb8b2db4675cb6c2b0c30acfc016e53dc0545ea6bcfd7b124614871bd871916f21dc90906f7a4636ab0d3610520ded41c65b8c8b225192ac4ef2d40bbb4b21c6956146b19d82db26758aac2b4c7f00f8014f229643ec8c2698acb0d93748439120d24591ec88 else 0xac56186c16d821b09535d0039801bda838c871a55851acf028ceb15585698b929fc03e001bdc8390872255951aef02ddc599d72db0ac30c2b3f005b94f700e37b0e31bde918daac34d8414837b507196e322c89464ab13bcb502eed2c871a55851acf028cec16d933ac55615a62e4a7f00f8018b230e4375e91907b7a0a521da) else (if k < 43 then 0xdaa78d4b1966d53443db46f61f6314da7e898ac30d8374629ace3111621ec68264870b50c482ed2306f120d848acd52cb6c11592dac43612a6a8cb7400e601156a22d325aa591511a9a31bda7d90fd19ba46230c2605361c6322c63d9104d10e26a1a90606f1a0d948aed531a66115a2dae9435ce0394045da89b4cb68f6d14d else 0x2b059894cb8f621bc27d605311f97629ac334dcc0a6038ae455c7ac208e21acd40520634811bae8335225b5402d9a4538b6590cd4a84a301156a22d325aa591511a9a32c5a37b4fb21fa317da6e906f5b118613029b0e3191631ec88268871350d4830378d06ca4576a98d3308ad16d722b09434aab39c05016e501176a26d32)) else (if k < 46 then (if k < 45 then 0x22b29438aabbbc05018ed00b3729a314dc7e8d8acb0d9374829b0e3191631ec88268871350d4830d2346f1a0d948aed530b6c915a2dae43652a728cc7800ee0151229a42c5c7e905f71ba51bd8c46584c8a6d38c845907b2a09b21c6d43920c8de441b49161aa6b4cd22b65b608aca50e2aaeef014063b4045c48988cb129d85 else 0x61eae823486ab5004816d200eb51cea27548a85110906a44c02fa853499211154658150ba9971ec06e61886308c14c0715d8a591571eb0375d066a44b6a80d30110b22d544aa2978c8b19551eaa6e358808a553898c5018600f4d14d8718c6f1a0d948aed530b6b90d94a9ca331e003b8014da71906f220da48b0d535a6696d8) else (if k < 47 then 0x4816d200eb51cea27548a85110906a44c02fa853499211154658150ba9972c4222a0b300f6017c26e606efb10c3eacc2305301c573f2ac52c8ab8f5822aa375d066a44b6a80d300e951caa26548889170a261205429a8c9119611254588853429d752ae22a4b308f6117c46e646f0310d3eae2984e2c1f966298c3307ac915 else 0x66114c27160fcb314c619845587aba08d21aad401205b48020d489804551960542ea65cb1088a82cc03d805f09b981bbec430fab308c14c0715cfcab14b22ae3d608aa8dd7419a912daa034c045c2898481519611254588853429d752ae22a4b308f6117c46e646f0310d3eae2984e2c1f966298c3307ac91561eae823486ab5)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 0x294b113a5954ca9aa0a1eaa2f587a98a5538987e298a030c028cc4f987531c9f3abc7378453131f273c407d14aa21509ca41785ef091f2c2e29754e61915113c5958caa2a0b53162f5c7aa1b8c6200c200a5314261dcc249827322d544aa3d5452a9c4c6280c300454166014c0715cfcab14b22aa375d066a44b6a80d3004549 else 0xe29cb3228a52c44e965532a6a8287aa8bd61ea62954e261f8a6280c300eaf1cde164c4e78313101f11488a5510a84e520bc2f7848f961714baa730c8a889e2cac6551505a98b17ae3d505ea9b8c1ba6c400fa53080294c50987731d1e393c2d98e6e8926114a4c78273139d45aa895480f04e420ba2f7448f161614b8a72cc8a) else (if k < 51 then 0xa99cd312344051145220a09b4414d1648bd31228224cb2599495400a6009e91491282213607490ed11222402d14084d120948b01120090b09c8417444e965532a6a8287a98a5538987e298a030c009ca417844f165632a8a82d4c58f5417aa6e306e9b1003e94c2005b31cdd09cc4e7516aa255203c139082e8bdd123c585852 else 0x1b10eda3aa6734c58d836016b4246830d901411328a28989220a09b4414c9c8a2c917a624505e888932c96652550029802936506c3b10edb08c42c702701d1339260d845ad891b0c38405444d228b2626136c82a13924594892848a8bd21226582c528a9c03212a5006b10d2213c4516c9ed87a2283418882708e9b06c43b68e)) else (if k < 54 then (if k < 53 then 0x48251388458089006ac0d1813b01d64a2893d103ba1e6030c04591626135ce850e9106b02d487681d493992184c488100a4500880040f07de0b3c11780ef149128222444268904a458089001b00b5a09b4414c9c8a2c917a2224cb2599495400a6001b08b5b09b641509c922ca44942f48489960b14a2a700c84a9400f445068 else 0x1c3078450069e2d247639d40398020343e6858d089a1d24a2081cd0f105200a00044903b81e5c1ab8b511d9e752048784d120944e21160224003ba1e601ac0b521da07524e6489100c224028447a280261088001ef0d1703bc275ca4894110eb007703cb861708b02c4826b1d091d2072241ab8b511d9e75204888612121e134) else (if k < 55 then 0x54404883cd0b16351822581cd0f102718a401400002a054804903ce0b18351c683844c0e9051009e00016101a1f3422681cd0f105200a00009807a807503c789cd290e18341a78b491d8e7500e60009907aa07543c809ce29105020307044f16121334e800e87390005683ea009a0b28353c68784540ea051209e401d40f1e52 else 0x5465188a39022328044a8bb0085f10426102811101e22423cf640d9035927c1d480a7c11e0e2e206c318804bbccc5594a969e2a3a8c5484f2394609abf3500a909c40a8445078a9a8e2126a218f6627861b286b34f85a9051e1a2e387858a0d2b8e63150e02140001c052c402808b078e16146a00d000012051840007c000280))) else (if k < 60 then (if k < 58 then (if k < 57 then 0xe3c408868d8f35907c1948027c06ca6d74d2e9a3d365925a4d1c4909140924424f800f006c24d6492c9334965928d491c491122a20424502491093e003c01b2cb5d94bb2cc4194823d9659e5a64a8c231021328e3d8242fc84020425d027910f1e204238f638d8f35907c194800f081e0c6301b0cb5994b32ca459a832d046b2 else 0xaecd3d967a3582d2e44610081516600e8c397c39097409e8e35823110f1e2044346c79ac83e0ca4013e027226b325d892cca5d846b25d81987b28f2d304465008951760108c3c84c2050471cc11d7e38f11221c3c3cd44108d51007b193c038972ec2966124c152049ae5a5c88c20102a2cc01d1872f87212e813d1c6b046221) else (if k < 59 then 0x200ec71d4e281c6c24d64928e35d12fb85d6d2c9119c4ba2cd25964a35223348f44b4891122a208c20848a049470ec10088491073e00eb71d2e271c6b26d949ae924dc2eb8964d2e914dc46a65d69984b28923368f48b4911132a228c24849204a4710c1057e091081e12421cf603b227544a089b0c35982fc45d852cc11a24b else 0x68129944a8da4d24e20d1219e411132d204445004950f60008c1d7c041e6824cb799ecdbcdb564cf468ef31a6557b65d9962d391171226669249340867105469268b4472d224448848a049470ec1017e03b15752aa05528ab5ca2faa97288c9a3ca2d148e008803ad474a89c51b2535ca49a89728a6a175223268f28b4523802)) else (if k < 62 then (if k < 61 then 0x22eb2cc212c832882d224448b47909140928e1d8202fc02ecc9c711a9975a66129644889969022228024a87b000460ebe01ecdbcdb7a34e24534d97644eb45a6d2491819681099419c4151a49a29c3da23969122245a3c848a049470ec1017e041a681ccb499e6e3edb7a36aa98bf3269c34c8e345c2897654eb65a71249981a else 0x66584ceb6dd2da6e675345f98bb2a71b234ca069b28b5d149b65f68a6da3522eb2cc212c8328823348f452e7b3472d224448b47909140928e1d8202fc0814d00995d33a5c7636ea6cbb3271c50369370bb236116b225f6ca6e23532eb4cc252c8919b47a497419a432c822265a40888a0092a1ec001183af80584c5d9538da35) else (if k < 63 then 0x61650165358baa11954a165f2d2e0168082bf017d60fbad474a89b7dd4997df2ebc9c508cfa8136c94d72926a119d4a265f4ca6a17524b12464d1e525c866805a28b442380813f007d5cfba557628ea5130f975f4e2aa050a6fa4d52ebad829ac5119e4a285f50a6a97534b1446511e5a5c96682cb04b44910a2a108c020b340 else 0xac5172105a50cc8951349949c21a2033c0835503a969540df83bd0478d352d1f5bbcaa7dec9bcd32ed2ac78eef17df4d2a6975c652bd32ebc9d51629390971125a54cc9248a6800ce020f5412a5bd477a8bb53ed37a26664ca89a4ca6880cf020abc057582e9b5dd4597d75016465528597cb4b805a0204b4016572cec2dd45a)))))
def rowBitsB64 (k : Nat) : Nat := (if k < 80 then (if k < 72 then (if k < 68 then (if k < 66 then (if k < 65 then 0x42b9e2e52b075d89ba9349a85d71b04a7126b125f4ca6a1193479497219a032c0803e68a55cfac1e49aa5d75b05271329aa8d28ba8b3004b10ca020d540ea55545fa8d343d9379a6e224b49a48a3022d001324338083d504aa0cf40de56550474d34ad1e5bbafb4de89aa9e2ed0ac74eee97de4d286971c64abd270925d753a9 else 0xebb1375269878b93a6dd2fba537926a175c6c129c49ac4919d4a26a045b2417d329a85f448c9a3ca4b90cd0196042a98452baa600fc15e80bcaea4d14ab9f583c5ea530f9a2775a6e94cb9426de2fbc537d26a975d6c149c4c8cf25145024d925ae494d52fa4534d1a5175166009621940436984d2bca604f401e585276a4d1) else (if k < 67 then 0x130af21812d0059610c0553b4268815cb1721582aec2dd45a6162e3e9b54bea94d62ea89c288caa50b5012d900be597c94b810a86110aea1802f055a02b2ba13442ae5d60b17a14c2e687dd65ba4b2e409b58beb14d72eaa9c2c8cb250c5014d905ae097ca29965d252c0436984d2bca604f401e58530174ed49a28573c5ca56 else 0xbeaa68b34a6e3015e4b8407fdaf9b56f6c1a181c2acb60901ded34d8b484bb6ade083ab0454ef02a967b14f328bb02b157d927754beb17554e96b125c80388081b1075e08b9a635a30b75ceebaa8d7b025d5d5863ec07a005f3560c404c58185c5936617cc50005f020a6404c572eb030bcb9a152e2c9b30be628002f810d86)) else (if k < 70 then (if k < 69 then 0xad8d5c22186c109816b59eab5d42bc80ef5aba1812b00556101da02f42985cd0fbacb572a5c8136b2c147614ea28a6ba4cb2ea6d801384b5807fdb0686070c12055425dad59017e134bef62968a3cca5ba6fb24ee9b8807edaf8b5696c0e283c3048555697ed554469ae0cac0d52ed8ac84bf11a607b16b4556ea3eca7a14775 else 0x8861b042605ad67aad750af203bd6ae84f54c095802a69a96101da02f42985cd0fbacb572a5c8136b2c147614ea28a6b97d429aa932cba9b6004e12d6021f5c32b63d70a821102e2b84be7facf552ea034d6bc7e0aac0555740b07cecf97a04c2c6879d652b9474945c7d36aac1376125f54a6b11954a16a025b2035c087570b) else (if k < 71 then 0xb029d8017cc2f94a0021abc2575ac4bc5cef12b983d4102320061a61582e765cbcc1a1657185c5d366ac0b7602ea04be594cc2e949c021f5c32b63d70a821102e2b84be7facf552ea034d6bc7e0aac055574069a560f9d9f2f409858d0f3aca5728e928b8fa6d55826ec24bea94d62fa64655285a8096c80d7021d5c2eb63570 else 0xeb7560e517d83baab729f603d0073dee5bd637be247fc6f98cd37ad245bc6aa920cbc0d72edcac8cef197e45532698a0c62d172ec6ac616eb41cb82165f64eeb2a8c7b00f301d17b9af595e77bcbb7c1d7822e775cbabab0c7d80f400d2b2c0c58005f01711425634c4bc5a0a6404c572e698160b1d962f2e68555c597164d98))) else (if k < 76 then (if k < 74 then (if k < 73 then 0xdd0d5a12b2d613bc2ae5e045c00b582c7658bcb97164d98b029d803a8077c4ed896f142d6564478898cb19e25aac77595c6408058165e31cf7b96f58deff8d3b797ef34db065e06b97d734aaf6016853cc0745ee6bd657bf637c46a1bdf311def34dcb48d6f141d7822eaa8cbb6ab223bc45f8d54c1a618316b45a0659762562 else 0x4acb584c362e203fc077855cb9e9f8116ba560059a60582cbc520a51d962f2e7650b8b26cc5814ec01d403bee76dcb7ba17143e18642acb8f1731a263c267b96b11e2c852d0858c36ae213fc277895cc1ea08118ba58d30ac175e2b052e02597983b2a5e593061a147580ae29d203c2e775cb9ba1d0c2e156dc79b8f16b1a130) else (if k < 75 then 0x63c10d5a12b2d6130d8b880ff01de1572e7a7e045ae958016698160b2f1482947658bcb9d942e2c9b316053b0075010f86190ab2e63c267b96b11e2c852d0858c36ae213fc277895cc1ea08118ba58d30ac175e2b052e02597983b2a5e593061a147580ae29d203c2e775cb9ba1d0c2e156dd0c80f371e2d634261b98f043568 else 0xd34ad0601685c0c06ae0d3c147839e472c895c1cd199f030deb190ab82ca37fb0f960ef1aa9983190330bb1ab1883967760bec9758561ab72e0e0410072b2e861ccc186458b2b260eec2a8e83025d61586c1c082005f38c312e1634acb03178541403b14b000c31ae1734aeb035785c1418082762cbc61a0a5700adba190186e)) else (if k < 78 then (if k < 77 then 0xcb5800d461a4c281876989460c2c2dcc2db0ac30c2b15573398b500ee0356569caa395cecb9594acae660cf2986458b2559564c3fcd4eb2558d42c1dd82fb2695e0c0ad0c8182b72e0e01dcb6a60d2c141839657448e691298187058cab290b78276530dcfd61f0c156f50c87790bf29a63831ab4616ebc1cc8218775cbec2a8 else 0x3d6862cac8cab72b623cc4678d6ab9e218516c65610598625c2d0d28feb1dd734acb03178541408080d4c1a58283076c8f08ddd1a53030e0b79173196f0564861ba1cb42d62adead8cf3199e45ab0788a146319630c6b85e1a5c24b3bb077595c640808000d591a7228e477aeed5d2b219e430c6b75cab22b172ac4675d6a59d) else (if k < 79 then 0x15705cc50f5a18b2b232adcad88f3119e35aae7886145b1958416618970b31d486947f58eeb9fd434acb03178541408080f08ddd1a5305cc65bc1592186e872d0b58ab7ab633cc667916ac1e228518c658c31ae1763ab0d2e1259dd83faa77595c61e948100ba2a000357069e0a3c1df1bb634ae0ee88cf8186f5bc655c17314 else 0x82430694ad591a721570504aa391292b9d872b043bd2b219e42dca9d68c31bf4d58b0559142cac977f98f930bed1dd7551b0602060317061e091c0b7810f07430e660eec1758561b0702080156e56c4618970b31d486947f50d2b2c0c5e150502020156f56c6618d70bb1d58697092cfea9dd657187a520402e8a800095c1dd1)))) else (if k < 88 then (if k < 84 then (if k < 82 then (if k < 81 then 0xe5b130616090c1a52b56469c882c0ab8282551c845c1292956e73b0e560877a56433c85b9558c986358b0559164bbfcc33b2775cbec1a568300b42e060317061e091c1a9234a441e0d38cb78156f504843c1471ba1873309490877256333c65b913ac98627e98b15df06156350b0b259fe59dd82fb277596e5c1c08200c4c185 else 0x2b219e42dcaac64c31c38b5baf0b2cab22b583cb06764c2c2e0c86810901892b0a5484ad269aacb4d9414a559540d28d922ca9468ab1bbcc769843912ac99d92db4ac38c2c43805b9855655a699ce3398b5018b2b0e548cad465a4ca0e569b05b94ab2281921caa36128c90e34ab06760b6cab0d30aeb130aac2c8b7f806734e) else (if k < 83 then 0x129290ef4ac86790b72ab1930c70e2d6ebc2cb2ac8ad6172b43ca3cb06764f2b18585c18c72a1a042406acad395058a8e522e29498ab7bbd876b043c12b299e52dccac68c32438c5bb055955acae5787970c2cced1e5733b0b530f0b4280631508018b8b0f148e2d495a52a0f169c85bc4ab8282521e2a391e0c3b984a4a43bd else 0x38c2c43805b990b0151229a43f48c46584c9c6461b04590871a4191bc89161aa6b4cd4132378906c16d822b29438aabbbc05018ed0086c254d51966734b6719cb2a9aad04877a5642ac8ad6172b43ca3cac616170631ca8681090087825652acaad6572bc3cb8616795ccec2d4c3c2d0a018c5420041e2d390878a8e47830ee6)) else (if k < 86 then (if k < 85 then 0xc006f820e621cc956d46cbc0d771a6764b6d2b0e30b10e016e642c038e2c3946f8a4656ab4d3690530def41ca5b948b3251b2ac8ef3540cbb4d21ca956946c3c0c33b45b6ccec155a569cb9321e0430062ccc398dd8a4661ee2829c877b51a693437c107316e622ce9470ab2bbce503443992ada8d9781aee34b6e19d92db4ac else 0xd64db2935d249b85d712c9a5d229b88d4cbad33096512466d1e9169222265445184909240948e21820afc122103c248439ec05044d861acc17e22ec296608d125d7669ecb3d1ac169722308040a8b3007461cbe1c84ba04f471ac1188878f10221a363cd641f0652009f006f7a0e521ca956946c3c0c33b055695a72e4c87810) else (if k < 87 then 0x2cc212c832882d224448b47909140928e1d8202fc06eaadb5540aa5156b945f552e5119347945a291c011006e28da5138a364a6b9493512e514d42ea4464d1e5168a47004401bae36dc5038d849ac9251c6ba25f70bada592233897459a4b2c946a446691e8969122245441184109140928e1d8201109220e7c01b8e369c4e38 else 0x92cd0596096892214542118028266e36da6cbf317654e36469940d36516ba2936cbed14db46a45d659842590651046691e8a5cf668e5a44889168f212281251c3b0405f809c99b4e17664e38a06d26e17646c22d644bed94dc46a65d69984a59123368f492e833486590444cb4811114012543d80023075f005d9538da3522eb))) else (if k < 92 then (if k < 90 then (if k < 89 then 0xf969700b4037166d2c9c59ba5b6cb49aca02ca6b1754232a942cbe5a5c02d00dd7db6fa81f6e28da5128fb6d32fbe5d7938a119f5026d929ae524d4233a944cbe994d42ea496248c9a3ca4b90cd00b4516884700dc7db4fa71f6d2add51b6a24df2ebe9c5540a14df49aa5d75b05358a233c9450bea14d52ea696288ca23cb4b else 0x23268f292e4334065809ca5b4f97694e3ea07926f97676e26da4cbef14df49aa5d75b052713233c945140936496b925354be914d346945d45980258865005da138f24d42eb8d82538935892fa653508c9a3ca4b90cd0196017694e3e9354baeb60a4e2653551a517516600962194037576daea05d28bb6cb2faea02c8caa50b2) else (if k < 91 then 0x52faa5358baa270a232a942d404b6402f965f252e03ae174c29c85b4bb7566dac9384bb0a717502c538526b975f6e16da2c8d025162fac535cbaaa70b232c943140536416b825f28a6597494b00eca5d54a8296e3cda78bf497684e3c46a540eb7536da69378bee94de49a85d71b04a7126b124675289a8116c905f4ca6a17d1 else 0xed83430385596c1203bda69b1690976d5bc1075608a9de0552cf629e651760562afb24eea97d62eaa9d2d624b9007100ec61d4c28184a30db30bec280c232c9430be628002f80eb5dd2ba7176e98db3126ba80c29ae5d548cb250c2f98a000be03b217542a085b8b36964a42db54bf097604e2c468540ab74b6d9693588cfa51)) else (if k < 94 then (if k < 93 then 0x75e6e149c51b4517d529ac4655285a8096c80d700bb5a72149ae5d7db85a71529ae932cba9b6004e12d6020d0c0e18240aa84bb5ab202fc2697dec52d147994b74df649dd3710106b6076ad2d81c50786090aaad2fdaaa88d35c19581aa5db159097e234c0f62d68aadd47d94f428eea17d54d16694dc602bc9708107b6096ad else 0xac2b75c0e981375ba9f2fd65da939011ab503edd55b6aa4e02fbe538126b175e6e149c51b45119f4a2aa04dba497d529ac5f4c8caa50b5012d901ae040ab8056aeadd30bb2075405dad390a82049c25da5b8ab6952fc0538526b975f6e169c548d025165028dd29b6514d72fa8535526597536c009c25ac02c2b2ed49c8126b1) else (if k < 95 then 0xba80c29ae5d548cb250c2f98a000be0416280c4b089d6bba574dc4ea58bf117614e2e468940b374c6d98935c8d025162fac535cbaaa70b232c943140537402f985f2940040a28044ae89d2c3b17752e9888bb12718502e538926c17606e18da308d0a5172fae5360bab270c232e9435405b7416d825f2ca66174a4e0105ae035 else 0xb12b175bab0728bec1dd55b94fb01e8041af81deb4be07241e3824669bd6922de35549065e06b976e5646778cbf22a9934c5063168b97635630b75a0e5c10b2fb277595463d80798107be097adef3bde5dbe0ebc1173bae5d5d5863ec07a01056202c2c184db0ea30bec280c232c9430be628002f81025e00bab977618ea3130)))))
def rowBitsB96 (k : Nat) : Nat := (if k < 112 then (if k < 104 then (if k < 100 then (if k < 98 then (if k < 97 then 0x10ac2c3b5868ad5d0972c5840ec59d4b24d72ebedc2d38ab68b2fac535c8cb250c5014dd01b6040223458ae89610a4d82ec0dc3138b14d849985d51b80270a6d0106be077aaaf2fde69b60cbc0d72fae6955ec02d0a798107be097c1a381c6acbe0911a6e5a46b78a0ebc11755465db55911de22fc6aa60d30c18b5a2d032cb else 0xd15aba12e58b081d8b3a964c425ca937017e029c2935cbafb70b4e2ada2c8d025165028dd28beb14d72fa84659286280a6e80db02256442c5d59008a0b0c061575868b15d12c212f589888d153ad674ac5cad37097e129c49360bb0370c4e2c468528ba8156e96db2ca6c17d529ac9330baa37004e14da02276446c5e590286) else (if k < 99 then 0x208017ce89c511897914097802eb08a02b1da23442ae5cb912c167618ea3130b97204dac5f58a6b97554e164659286280a6e805f30be5280089451089751401882af015d5d11a225730b05cbd126183440eb31d2617214dae5f5ca6c17564e18465d286a80b6e82db04be594cc2e949c02276446c5e590286010ac2c80c076b else 0x72e0d840f05a6103960f2412455605fc15529a6e83310360bb7ab242fca698e0c6ad185baf07320861dd72fb0aa34d2b41805a1703020f841305be106920722b30824677c0d37ad242ee0b78e0ec41183bc6aa660c640cc2ec6ac620e59dd82fb25d61586adcb8381040206cc1d88230699168cadd83bb0aa3a0c09758561b07)) else (if k < 102 then (if k < 101 then 0xbc820ab40565742b080ed017a14c2e687dd65ab9574965c8136b2c1476145f58a6b91964a18a029ba036c08d5918b1916442289c311857761eac5d44bc84ef62ba2812d00596109da12f449860d103acc572c5c8536bac157616ea2ca6c24cc2ea8dc0138536808333036608c2a992ec6ac60bec9a578302b432060adcb83807 else 0x269a96101da02f42985cd0fbacb572ae92cb9026d65828ec28beb14d72fa84659286280a6e80db02356462c6459108a270c4615dd87ab17512f213bd8ae88f554096802c69ad6109da12f449860d103acc572c5c8536bac157616ea2ca6c17d529ac9330baa37004e14da02376466c64d91286210af6c88c07fb0f55aea134d8) else (if k < 103 then 0xe077c0bb841d882307760bac2b0d838104017b1445634c4bc5a0a6404c572e698160b1d962f2e68555c597164d98b029d8017cc2f94a00226bc4575dc4bc5cef12b983d4102320061a61582e765cbcc1a1657185c5d366ac0b7602ea04be594cc2e949c02376466c64d91286210af6c88c07fb0f55aea134d8bc820ab4056574 else 0x1b05f60d2b41805a1703020f8413083490391598412334deb4916f1c1d88230aa90bb72b233bc65f9154c9a628318b45e06617635630b75a0e597d93bacb72e0e04100836103c169840e583c90490d382d255bc8aa960cc40d82edeac90ef217e55534698e0c6ad182ec8ac656ebc1cc82185f68eebaa8d830103020f841305b))) else (if k < 108 then (if k < 106 then (if k < 105 then 0x892d1058d36af613fc277895cc1ea08118ba58d30ac175e2b052e02597983b2a5e593061a147580ae29d2045ee8adcc9ba350c6215edc7fb8f56b22134dd135a22b2ee13bc2ae5e045c00b582c7658bcb97164d98b029d803a808b45148991146165dc47a8990b1de25dac77595c6408058165e320d840f055605fc0d3741988 else 0x13fc277895cc1ea08118ba58d30ac175e2b052e02597983b2a5e593061a147580ae29d2045ee8adcc9ba350c6215edd1980ff71ead644269b993044d688acbb84d362f603fc077855cb9e9f8116ba560059a60582cbc520a51d962f2e7650b8b26cc5814ec01d4045ae8a5cc8ba31146e18cc2bbb8f57322264c277b97711eac) else (if k < 107 then 0xcc2ec6ac620e59dd82fb25d61586adcb83810400d312f5634acb03178541403b14b000d31af5734aeb035785c1418082762cbc61a0a5700bdba3301a6e64c1135a22b2ee134d8bd80ff01de1572e7a7e045ae958016698160b2f1482947658bcb9d942e2c9b316053b0075011b86330aeee64c277b97711eac892d1058d36af6 else 0xd583d30c830eec2ecc3b98bb00ee03fe58333036608c2a992ec6ac60bec9a578302b432060adcb8380772dfb83e305a6103960f2412455605fc15529a6e83310360bb7ab242fca698e0c6ad185baf07320861dd72fb0aa34d2b41805a170301ff83e705be106920722b30824677c0d37ad242ee0b78e0ec41183bc6aa660c640)) else (if k < 110 then (if k < 109 then 0x1fe23bc6bb5cf50c48b642b102cd312f5689947f58eeb9a565818bc2a0a0404087610bc18d845248bc7158d6b81eb06448c98cef82ee43d5d1a5a30b1a6f5ec67f8cef22ed83d45123190b1a635eaf132e2259dd83bacae32040400087c90c918f245978a2eb890ff21ea3642e699176b9dd75d96772d600439885b0c6622862 else 0x19a6e5ec47f88ef1aed73d43122d90ac40b34c4bd5992a44ca3fac775cfea1a565818bc2a0a040408bc7158d6b832633be0bb90f5746968c2c69bd7b19fe33bc8bb60f51448c642c698d7abb2558997112ceec1fd53bacae30f4a40805d1500021f8433063e1168e291ae308ac47fc0f57b22334e0c98a36b46565dc669b97b1) else (if k < 111 then 0x382d255bc8aa960cc40d82edeac90ef217e55534698e0c6ad182ec8ac656ebc1cc82185f68eebaa8d83010301d1839b0596077c0bb841d882307760bac2b0d83810400d372f6234c4bd5992a44ca3fa869596062f0a82810100d37af6334c6bd5d92ac4cb88967f54eeb2b8c3d29020174540005c611588d3832628dad195977 else 0x6a61dcc5d807701dec3b585bb10b3158c1e18631867616a61dcc5d807701cf8397058e0ff913b817f034dd066206c17d834ad0601685c0c07460e6c16583f647c48a1c1f319df034deb4916f1c1d88230aa90bb72b233bc65f9154c9a628318b45e06617635630b75a0e597d93bacb72e0e0410073e0e5c16383e257fc8f990d)))) else (if k < 120 then (if k < 116 then (if k < 114 then (if k < 113 then 0x973943a585caadca1921e723c62c694c3931e48bb115616b298705c487f90ef2aed93d471a2d90bc60b34c8bd60fec1dd934b0bd32260444077cced996f342da87b30c655931e266334c764cf32d5a3c49163228618655c327f64eed2ece3d311a019061a595e9a7738ee62ec07832ee6572cc38c8598ad64f2c9e1863186165 else 0x2e3259fd73bb0bb30f4b4480641510015b9432430e4c7922ec45585aca61c17121fe43bcabb64f51c68b642f182cd322f5864ad1b28fec1dd93fac69617a6324a898111021f2c3255664c794cf92d663c61166228c18715c4a7f94ef32eda3d491a3190c1a655eb2c95e365c64b3bb47f5ceec2ecc3d2d120190544007864eec) else (if k < 115 then 0x63228018595c1a7f34ee71a4d5e82d499a53282676b4f065dcca52630ccb76972c96e6563461921c642cc2acaad64f2c99da5a9c78622c0318c30b2b834ee71dcc5d80d565a6ca8d97798ed312ac99d930b0b730aacab0c2aae67316a01dc030e0b890d322f5864ad1b28feb1a585e98c92a260444030e2b894d32af5964af1b else 0x78962c6b1998a1a619970d31d88b987f68eed9fd834b4bd3992646c08c80f09ddd3a5345cce5bd1594187287350b68ab9ab673cce67a16ae1e268b1cc668c33ae1b63b317362a69ddc3fb277697671e988d00c832300356769cea39dded3b5a4aceee64cf398665bb4559d72cc3cd861aac68ab2ab593cb267696a71e188b00c)) else (if k < 118 then (if k < 117 then 0xc59987324666a34d26907334d92dcc559540d10e651b2f035dc6a51a21c89564cec96da561c61621c02dcc858055655a69e4d339c6135700957256cc619970d31d88b987f60d2d2f4e64991b02320157356ce619d70db1d98b9b1534fec9dda5d9c7a62340320c8c0095d1dd315745ccd0f6a18d2b272ae4ad98f3319e75ab6 else 0xb6b9661e6c30d3cb267696a71e188b00c63228020f369cc43cd4733c1a7734949c878a56633cc5b9d58d9865871ab766166956656b4b9621e61e5a33b67960c2d2e0e639917022a0356769ce82cd47391734a5055c5ded3b5a21e4959ccf396e85638619a1c72dda2acead6d72cc3cd861a6770f2c99da5a9c78622c0318c8a0) else (if k < 119 then 0xec29c5d40b14e149ae5d7db85b68b23409458beb14d72eaa9c2c8cb250c5014d905ae097ca29965d252c028296e3cda78bf497684e3c46a540eb7536da69378bee94de49a85d71b04a7126b124675289a8116c905f4ca6a17d123268f292e43340658043c52b3156656b4b9621e61e5830b4b8398e645c08a8043c92b3956756 else 0x2faa53588caa50b5012d901ae037586db0a06128c36cc2fb0a0308cb250c2f98a000be037176d2e9c5dba636cc49aea030a6b9755232c9430be628002f80dd85b70a8216e2cda59290b6d52fc25d8138b11a1502add2db65a4d6233e9454bea94d62ea89c288caa50b5012d900be597c94b80dc85b50a7216d2edd59b6b24e12))) else (if k < 124 then (if k < 122 then (if k < 121 then 0xa4e00ecadd55a82b6e40da80bf5976a4e4046ad40fb7556daa9380bef94e049ac5d79b8527146d14467d28aa8136e925f54a6b17d3232a942d404b6406b809cadb50976b4e42a08127097696e2ada54bf014e149ae5d7db85a7152340945940a374a6d94535cbea14d549965d4db0027096b005da939024d62ebcdc2938a368a else 0x6c4e449360bb0370c4e2c536126617546e009c29b403b227544a089b8bb6974a44db58bf117614e2e468940b374c6d98935c8d025162fac535cbaaa70b232c943140537402f985f294003ae274c49c89b4c37576dae9388bb12718502e538926c17606e18da308d0a5172fae5360bab270c232e9435405b7416d825f2ca66174) else (if k < 123 then 0x6d649c25f80a70a4d72ebedc2d38ab68b2340945940a374a2fac535cbea11964a18a029ba036c0815900b15d63a627642ea84bb6272250429388bb537166d2c5f84a7124d82ec0dc3138b11a14a2ea055ba5b6cb29b05f54a6b24cc2ea8dc01385368058585dad390a4d72ebedc2d38ab68b2fac535c8cb250c5014dd01b6017 else 0x1ea08118ba58d30ac175e2b052e02597983b2a5e593061a147580ae29d2046ee8cdcc9ba350c6215edc7fb8f56b22134dd135a22b2ee13bc2ae5e045c00b582c7658bcb97164d98b029d803a808d45188991146165dc47a8990b1de25dac77595c6408058165e320b6406c5858eb85d30a6ec75405fb0bb5a7212358a081bab3)) else (if k < 126 then (if k < 125 then 0x45988a30c8623062ed83d30c830eec2ecc3b98bb00ee046ee8cdcc9ba350c6215edd1980ff71ead644269b993044d688acbb84d362f603fc077855cb9e9f8116ba560059a60582cbc520a51d962f2e7650b8b26cc5814ec01d4046ae8c5cc8ba31146e18cc2bbb8f57322264c277b97711eac892d1058d36af613fc277895cc else 0x6b46565dc669b97b11fe23bc6bb5cf50c48b642b102cd312f5689947f58eeb9a565818bc2a0a040408b6114c191846248dc7198d7781eb06448c98cef82ee43d5d1a5a30b1a6f5ec67f8cef22ed83d45123190b1a635eaf132e2259dd83bacae3204040008bc9159193246978c2ebd90ff21ea3642e699176b9dd75d96772d60) else (if k < 127 then 0xd3832628dad19597719a6e5ec47f88ef1aed73d43122d90ac40b34c4bd5992a44ca3fac775cfea1a565818bc2a0a040408dc7198d77832633be0bb90f5746968c2c69bd7b19fe33bc8bb60f51448c642c698d7abb2558997112ceec1fd53bacae30f4a40805d1500022f8457064e11a8e311af708cc47fc0f57b22334e0c98a3 else 0x8f58b22534e4c99236c46585dca69c17b21fe43bcabb64f51c68b642f182cd322f583fb07764d2c2f4c898111021d342e6634d146a2ecc5595acc7a9990d32593bccbb68f52468c8c1869957ac9fd93bb4bb38f4c4680641869657a69dce3b98bb021ecc31963b316322862e193fb27a619061a595d9877317601dc05ee11988)))))
def rowBitsB128 (k : Nat) : Nat := (if k < 130 then (if k < 129 then 0x190544005c651590d3932648db119617729a705ec87f90ef2aed93d471a2d90bc60b34c8bd6192b46ca3fb07764feb1a585e98c92a26044408bcb15956b932653be4bb98f5846988c3069c57b29fe53bccbb68f52468c643069957acb2578d97192ceed1fd73bb0bb30f4b4480641510021f9433263e51696292ae328ac87fc else 0xa3990d1a675eb6c966366c64d3bb87f64eed2ece3d311a019064600784eee9d733c39a85b4ad9e18c9e673c4cc668c33b1d98b9b15356ad18655c327f64eed2ece3d311a01906460034b2bd34fe69dce349abd04d382f6434c8bd6192b46ca3fac69617a6324a89811100d38af6534cabd6592bc6cb8c967f5ceec2ecc3d2d12) else (if k < 131 then 0xb898d332f5a64b11b30fec1a5a5e9cc932360464030e6b89cd33af5b64b31b363269fd93bb4bb38f4c4680641918015ba432630e8c79a2ed455a5ace61c97131fe63bcebb6cf52c68d64331834d332f5a64b11b30fed1ddb3fb069697a7324c8d8119021f3c3275668c79ccfa2d683c65166a28d18735c4e7f9cef42edc3d4d1 else (if k < 132 then 0x30e4 else 0x0)))
def rowBitsWord (k : Nat) : Nat := (if k < 64 then (if k < 32 then rowBitsB0 k else rowBitsB32 k) else (if k < 96 then rowBitsB64 k else (if k < 128 then rowBitsB96 k else rowBitsB128 k)))
def rowBitsAt (j : Nat) := let i:=j/1024; let b:=j%1024; ((rowBitsWord i) >>> b) ||| ((rowBitsWord (i+1)) <<< (1024-b))
def rows (p s : Nat) := unpackRow (fun x => proto (x >>> 6) <<< ((x &&& 63)+p)) 15 (size s) (rowBitsAt (starts s))
end KnechtHalfDictionary

namespace KnechtHalf1
open SphinxSeed SphinxSeed.BitStream OMA.S_oeis_a366704 KnechtCover
def loB0 (k : Nat) : Nat := (if k < 1 then 0x23221b1a191817161523231b1a1413121110151b1b14130e0d0c0b0a14140e0d0908070a0e0e0908050403090905040203050502020002020000000000000000 else (if k < 2 then 0x5d51504f4e4b4a494847514544434e41403f3e3d3c453a393837414036353433323c302f2e37414136352c2b2a292726252436362c2b232221201f1e1d242c2c else 0x9994998e8d8c8786858c7f7e7d7c7b76757473727b6c6b6a6968676661605f5e5d5c5b6655545352))
def loWord (k : Nat) : Nat := loB0 k
def lo (i : Nat) := ((loWord (i/64)) >>> ((i%64)*8)) &&& 255
def shapeIdxB0 (k : Nat) : Nat := (if k < 1 then 0x3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040302010000 else (if k < 2 then 0x7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a59585757565554535251504f4e4d4c4b4a494847464544434241403f else 0xa3a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e))
def shapeIdxWord (k : Nat) : Nat := shapeIdxB0 k
def shapeIdx (i : Nat) := ((shapeIdxWord (i/64)) >>> ((i%64)*8)) &&& 255
def rows (i : Nat) := KnechtHalfDictionary.rows (lo i) (shapeIdx i)
def pts : Array Point := #[(37,1),(35,2),(34,4),(34,1),(32,5),(31,7),(32,2),(31,4),(29,8),(28,10),(31,1),(29,5),(28,7),(26,11),(25,13),(29,2),(28,4),(26,8),(25,10),(23,14),(22,16),(28,1),(26,5),(25,7),(23,11),(22,13),(20,17),(19,19),(26,2),(25,4),(23,8),(22,10),(20,14),(19,16),(17,20),(16,22),(25,1),(23,5),(22,7),(20,11),(19,13),(17,17),(16,19),(14,23),(13,25),(23,2),(22,4),(20,8),(19,10),(17,14),(16,16),(14,20),(13,22),(11,26),(10,28),(22,1),(20,5),(19,7),(17,11),(16,13),(14,17),(13,19),(11,23),(10,25),(8,29),(7,31),(20,2),(19,4),(17,8),(16,10),(14,14),(13,16),(11,20),(10,22),(8,26),(7,28),(5,32),(4,34),(19,1),(17,5),(16,7),(14,11),(11,17),(10,19),(8,23),(7,25),(5,29),(4,31),(2,35),(1,37),(17,2),(16,4),(14,8),(13,10),(11,14),(10,16),(8,20),(7,22),(5,26),(4,28),(2,32),(1,34),(16,1),(14,5),(13,7),(11,11),(10,13),(8,17),(7,19),(5,23),(4,25),(2,29),(1,31),(14,2),(13,4),(11,8),(10,10),(8,14),(7,16),(5,20),(4,22),(2,26),(1,28),(13,1),(11,5),(10,7),(8,11),(7,13),(5,17),(4,19),(2,23),(1,25),(11,2),(10,4),(8,8),(7,10),(5,14),(4,16),(2,20),(1,22),(10,1),(8,5),(7,7),(5,11),(4,13),(2,17),(1,19),(8,2),(7,4),(5,8),(4,10),(2,14),(1,16),(7,1),(5,5),(4,7),(2,11),(1,13),(5,2),(4,4),(2,8),(1,10),(4,1),(2,5),(1,7),(2,2),(1,4),(1,1)]
def rankCodeB0 (k : Nat) : Nat := (if k < 3 then (if k < 1 then 0x6b76757f7e87868e8d949399a8a8a84d4c575663626e6d787781808988908f96959b9a9f9ea2a859586564706f7a7983828b8a929198979d9ca1a0a4a3a6a5a7 else (if k < 2 then 0xa8a8a8a8a8a8a82c2b34333d3c4746a8515d5c686772717ba8a8a8a8a8a8a836353f3e494853525f5e6a6974737d7c85848ca8a8a8a8a841404b4a555461606c else 0x1319181f1e26252e2d37a8a8a8a8a8a8a8a8a8a8a8a8a81b1a21202827302f393843424ea8a8a8a8a8a8a8a8a8a8a823222a2932313b3a4544504f5b5a66a8a8)) else (if k < 4 then 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a809080c0b100f15a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80e0d121117161d1c24a8a8a8a8a8a8a8a8a8a8a8a8a8a8a814 else (if k < 5 then 0xa8a8a8a8a8a8a800a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8020103a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8050407060aa8a8a8a8 else 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8)))
def rankCodeWord (k : Nat) : Nat := rankCodeB0 k
def rankCode (i : Nat) := ((rankCodeWord (i/64)) >>> ((i%64)*8)) &&& 255
def idx (p : Point) := rankCode (2*((p.1.toNat/3)*13+p.2.toNat/3)+p.1.toNat%3-1)
def fok (i : Nat) : Bool := let p := pts[i]?.getD (0,0); decide (onFrame 1 p) && idx p == i
def geo := geometryCheck 1 pts idx rows
def tokenBitsB0 (k : Nat) : Nat := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0xce338584c338cea2102c290d233aa4338287e5bae54673887723cc3126358d60e8145133e6efa8b6157729090aaaaabc50304aaa9018548abf3caaaaaa955555 else 0x473028a64ff4a4484791bc8298ee906852b9bb843dd67382214f127541309955422131120d0a51f0017d55555524d113e0d0a36016b8a55a2aaa848565eb8338) else (if k < 3 then 0xb74da5491ff6dba497da04625c6bda0a25c7781190b3bc6b8288c4b8d644bc053b45cf948c859de35c147288822bb7480831a419ce31dc45e1e79ea748f7047b else 0x69906419062998e62150f0bd71e57ae294b40de4457530de3198c3799b4c08caa5578537955555555202b61a0a6318944642cef1aca16a892f084210338427cb)) else (if k < 6 then (if k < 5 then 0xe39c0c2da9515d17c5b34c7f1cd4419e59fca8ae91e6d96645a498b8e88a55906aaaca583bc5f35cef17cd716f628c05e06748339c63b88ca29906299062994e else 0x5748f21c7f1ed3aceb26cc2e9b16e89f0421f0aed204642cef1ae0aa50fc5179e7ac45b16d64ef24ed7161ac5f2561ad5927c9d6759366113e4f93e3993e4f93) else (if k < 7 then 0x344000f85f4834b14522b96fd23f8ee014d241a641809fb465ab4f2906921464572dfa554b1716e2d8e78775548b27d033dc9f27d0327c7345b45b45b16d6554 else 0xaa8e48ac2a2ba455477fa0f12e4b8cf0789731176158a2aa8eff41e30be5fd8455a46698d655956559aeb3a2e65a2e5193635c0ef25c8b28ca328cf350cc3001))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x1cc5c0d76952ac83a2aac8e63f8e629f007514f0f50c63129742c2093c11ea2adef5bf6f5be6ebadea9a4e8b9174a128ab7154b2152c4f292aaf3c4dddcb8c35 else 0xb96ee608717cc5ed9b54d9b54ce345d4b48cf73acc73aceb3acbf25ceb23c6738b72dc5f14c5307c359c6191dd465a2e3bb68c50dea429bca3296e2fba821c73) else (if k < 11 then 0x8ae99856c45b16d6694a280f5116f6e106a4a9154bf16f89268b8f633dc43f96f610be498c7056d8f50dd761d6b51ca325c7380ce6249a2e7598e5d91e2bd845 else 0xb11291c457607392e0840cc428ad88b62dacd294501ea22dedc20d49522a8b7c49345c67b89514cb7b085b0259a378ae9264b96e45aa84a28bc22515f6224a38)) else (if k < 14 then (if k < 13 then 0x9ca2608aedd2427cf2b622d8b6b34a515445bdb841a92aa96e418b7c49345c67b89514cb7b085f31ceb2fceb2fc5b0361be4bac298e69264baa85208bc2a28af else 0xc6313d46031a2b988e947b1ec571ed4575b148be9068e115cb7e955c40a7610b65b80847339e4d2a96635f4aa8dff295554a260be938f9784a515f6224e388ae) else (if k < 15 then 0xc3ff1603bc07722f6085fb94fe05f5914e0e6a2da459dc27c446f01df24728ae2b8ae2ba2d8b6b2079710aa29adc51dd465a2e3baa5888a4aaa5b907610b68e0 else 0x936471a2e5da859ae7195e8f6b58ad85f8dfc1bd54b316f6db841aa98c3d2a4fcaa4a97caa29947c545b591fca71dce52a1e979ce6f96e458fe2d8fe3f8fe29a)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x2505b897c2c558ffb7154fd1727d9f60cff27cd329c73fad44865d674fd071ec7737cb31fdcb7fdb391df776db7785b19c9bda1b7083551364ddc4698ee9867b else 0x34ca378847445f88c7445f8caa8eff0e6398de612649926499a22c8b16ec530c4d041ec51f442147c41073caa60de70ee3b80abf96714a5154543ffd446fb505) else (if k < 19 then 0x47fe94cedf51603bfc458be5fd8439d08b225c8b17cbfb08c32458c62f8b62fdc5d926458b761a22c921ccc25cbb690f2bc1dc7c21a1486f514ce551dfe1ccab else 0x699463798ae3ee8eb44992649926688b22c5bb147b2ac7f16c7f1fc7f14d61ff8b694a51be79305b4d3dac5318a3cc281dd6215db431a1626b00e71484188c19)) else (if k < 22 then (if k < 21 then 0xfca739e4e79a5a6b04d9364d8de4d9364d8de613dd1d688b17cbfb094a5294622c89722c5f2fec230c916318be2d8bf7176499162dd8688b248e30972eda4156 else 0x2512ebd82259550c194a824e87936399c454aa4a12e4b8cf425cc4595154a334ca334ca33dd2334cf345c82f8b7430be5fd84b4551ec6722cfc2b622d8b6b201) else (if k < 23 then 0xd8572955544b916318be2d8bf7176499162dd8688b249725e04b92f7106578a60e2862c52a4196854572dfa48327c9f33db767d534dd2b40cd32bc53071218c6 else 0x7f1bc8f32ac9b4e412e3bc131ca71bd554a335045c08b85c4f38569495549f26c6f395b63d4375d875ad4749cf725c6f38e1aee1fc7f1fc7f20ee3bdaf97502b))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x1cc6f00ae2b8ae2ba2d8b6b3402bc8217ee541e57453e5dc12a81506533c831ee8aab239adc529c8329c87a05426599645dc4f385694955546f38ec12fb4131c else 0x127c67b8873651057ca3980d5d70ce33aee09472c209472d8b51341821268b9d64398e5d91efe15ce877b06722c7b1fc7f1fc7b15cff47cd733ca71ec6f1cc73) else (if k < 27 then 0x2d9afa8b6b8a9502998ea5a3e7d9de619764bab6bda6695a066b9966799e679965392f025c97b9947c6318944baf2093755d0f41cdf2cca72acab2aca720c733 else 0x68d289555549b3be38e7aeeae30d6aa5bc110851c16850735b08a8cef290e7728c2839a9c448a3398a5523d485c6952b68318936698ef7151e5552468321c0ee)) else (if k < 30 then (if k < 29 then 0x9947c545b5929c77394a3d80df2cc7f410ac4f298a51cd44d1549525f0a59a66839ae55946b1529453c71c46800215403bac545557aa1941c18c62512bcf508d else 0xa066594e320cbd720aa3b8c846b01c44b8aa6171789caa3b8135caf29c7706c53f182aae95602499cf4c142d9932bb6dc20d54aa58b8b713d2a4fcaa4a97caa2) else (if k < 31 then 0x52519c8b3ed441063da982aca31ec5345b16cfb1ec533ec5bba0616c5b16c5b45b16d656ca7124d1719ee21fc73011670711562c6cc7b86bbc16ddb3ebdab695 else 0x640000116c5b590166599665b8ae3f94e73ca9829f648329ccf29f616cdb3dcfb20c8333f615f6e2616db70835318c6310115c041fd6e241c27c447b14c1f240)))))
def tokenBitsB32 (k : Nat) : Nat := (if k < 38 then (if k < 35 then (if k < 33 then 0xc6b810358d7f18c628b168973ca55236679664b9cf2a915b8c35aaa8f5132e216c574576f0b4348a6aa073d8734f429d83904351f3ca4642cef28c731aca1455 else (if k < 34 then 0xbdafae5cc0af610be61972949b1dc53213260c811023ee792be24226839c6579ae55d90e10b38ca71ecd329cab2acab29cb320ce51dcd3dac16cd18c6318be1a else 0x2ee7d9a6519564a7cabe823151efe1cfa22a94e4194e43704bc131c6f23cc9b453b45cf948c859de35c1445c08b85c4f3856949554ff34c9f1fc7f1fc7f20ee3)) else (if k < 36 then 0xd654a71ec5715c5715ec15d5221baeb89727cd31dcc63128cb1beeb86787c4bafa0873e24f8cf710e64f9a63bc145381473b1cf0eea4a3be54a801ff84d93661 else (if k < 37 then 0x999e6b9563b936616db70835318c6310115c041fd6e241c27c447b14c1f24052519c8b3dd7360d735ed5f3dcd336caf1ec9f528f89566ba0616c5b16c5b45b16 else 0xe906a2b96fd2959417cc799311e1950506161414e2baa3da9166e053b45cf948c859de3d8d7056df2b622d8b6b2029ce7926c53b42d8a67279adebfadebbab67))) else (if k < 41 then (if k < 39 then 0x6c53f182b0a16f53d3f34caf16d073ac9bd873f857e8a715fee7cbb6dc20d54a7e588e5b89e95260f29494a507aeba1dcc7b4f28b6b2538ee72947b02c48b68b else (if k < 40 then 0xc8922260649b26c6f26c9b26c6f2ac7730b8bc4e551dc09ae5794e3b83629f894e8a0cbd720aa3ba284c328c9b1df614c7be88a6171789caa3b8135caf29c770 else 0xc39ab81ced0b62d8b62da2d8b6b2a3d8f63d8efb0c7d1368785070aaaa3f8f63b8f63d8a63daa9275c0b8a3181e95b03ba8853534453956b62db188751fc7b1d)) else (if k < 43 then (if k < 42 then 0x55b001fca739e6cb05b29c7f15c9b1cfe46f26c6f1bc9b26c9b1bc6f38c2db6e106a6318c62022b8083fadc48384f888f62983e480a4a339163993e3993e39c0 else 0x7a8d329c6f7a549073e52f94946722fae8771b1697a7ab9311d1d1176fa90a195516c5b16c5b45b16d654d72ad431fd62911c49345c67b887339256c00098c62) else (if k < 44 then 0x478a1c6aa58b8b711a6538de6994e6994f41dc0719150ce791d1f2da4e794a99db6e106a3 else 0x0))))
def tokenBitsWord (k : Nat) : Nat := (if k < 32 then tokenBitsB0 k else tokenBitsB32 k)
def tokenBitsAt (j : Nat) := let i:=j/512; let b:=j%512; ((tokenBitsWord i) >>> b) ||| ((tokenBitsWord (i+1)) <<< (512-b))
def decode (j : Nat) : Nat × Nat := let u := tokenBitsAt j; (if u.testBit 0 then (if u.testBit 1 then ((u >>> 2) &&& 255, j+10) else (0, j+2)) else (if u.testBit 1 then (if u.testBit 2 then (if u.testBit 3 then (if u.testBit 4 then (if u.testBit 5 then (6, j+6) else (5, j+6)) else (if u.testBit 5 then (13, j+6) else (16, j+6))) else (if u.testBit 4 then (if u.testBit 5 then (19, j+6) else (10, j+6)) else (2, j+5))) else (if u.testBit 3 then (if u.testBit 4 then (if u.testBit 5 then (9, j+6) else (if u.testBit 6 then (17, j+7) else (12, j+7))) else (3, j+5)) else (1, j+4))) else (if u.testBit 2 then (if u.testBit 3 then (if u.testBit 4 then (8, j+5) else (if u.testBit 5 then (11, j+6) else (14, j+6))) else (if u.testBit 4 then (4, j+5) else (7, j+5))) else (if u.testBit 3 then (168+((u >>> 4) &&& 127), j+11) else (if u.testBit 4 then (15, j+5) else (18, j+5))))))
def lengthsB0 (k : Nat) : Nat := (if k < 1 then 0x8c8c8c8c8c8c8c8c807c7c7c7b7b7b7b717171716e6a6a6a6a696968665d5a57565656565656565454545452514f494949494948474747473a3a312722211a15 else 0xa3a29993939393939393938c8c)
def lengthsWord (k : Nat) : Nat := lengthsB0 k
def lengths (i : Nat) := ((lengthsWord (i/64)) >>> ((i%64)*8)) &&& 255
def gapsB0 (k : Nat) : Nat := (if k < 1 then 0x7e1f07c0c8080000000000000003f9ec730c6086002000000000000fe7e1d0300200000000000000003f9fc770ca088000000000000000fe7f1fc330200000000000000003f9fc7f0ec0e0060040000000000fe7f1fc3b83b81a8100000000003f9fc7f0fe0fe060080000000000f03c070060040000000000000000cc0000000000000000000000000ff3dc79800800000000000000003fcff1fe1fa1a0000000000000007f87a03000000000000000000001fe1f40f006002000000000000007f87f0ff03500000000000000003fe7d87c03c048000000000000005fc0fc0dc08c0080000000000001f60f00f00a000000000000000007fc3ec0040000000000000000001ff0ff0f00c000000000000000005ff0ff07c03004000000000000001bfc3f00000000000000000000006ff0ff0fc0f00000000000000001bfc3fc3f03c07018080000000006ff0ff0fe0d00000000000000000ffcf807006008000000000000003ff3fc1f01c020000000000000007ff3f63c230000000000000000003ff0c0000000000000000000000000ffe7f2300000000000000000000001e00c00000000000000000000003df28e008000000000000000000007c03004000000000000000000003f00400800000000000000000000fc08010000000000000000000003f02c04806010000000000000000fc0f01c020000000000000000003f03c0781e060000000000000003ec2c04c0200000000000000000003c03000000000000000000000007f03c02000000000000000000007bc3300000000000000000000001ff2fc12000000000000000000001808010000000000000000000000002804000000000000000000000000b013008000000000000000000002ff5210000000000000000000000ffcc800000000000000000000003ff33c0602000000000000000000ffcf01c0a0000000000000000003ff3fc7e2e0c080000000000000037008000000000000000000000001f83e070302000000000000000007f0e40000000000000000000000bf43800000000000000000000003fd3e0a0100000000000000000000001fe7e30000000000000000000000fe1f8d000000000000000000000001f87c30000000000000000000000001c0000000000000000000000000003c38620000000000000000000000fcb000000000000000000000000007186400000000000000000000000018400 else 0x8000000000000000000000000000000000000000000000000000003e7c7c3c0a0000000000000000001c1c0c0200000000000000000001f0f0d81600c00c00400000000007c3c3c0600000000000000000003f3f1f0580800000000000000000fcfc7e0180200000000000000003f3f1f87e07c03c03c03c0781e09fcfc7e1f83d03401000000000003f3f1f87e0fc0fc05400000000005e06010000000000000000000001f87c03002000000000000000000)
def gapsWord (k : Nat) : Nat := gapsB0 k
def gaps (i : Nat) := ((gapsWord (i/64)) >>> ((i%64)*110)) &&& 1298074214633706907132624082305023
def scoresB0 (k : Nat) : Nat := (if k < 1 then 0x122400000080000000000000018000000000600000000000006000000000080000008102040820404080060c08100041800204081 else 0x268c001801624000000000a)
def scoresWord (k : Nat) : Nat := scoresB0 k
def scores (i : Nat) := ((scoresWord (i/64)) >>> ((i%64)*7)) &&& 127
def startsB0 (k : Nat) : Nat := (if k < 1 then 0x280a4f30970121f2414440c84a90351fdc3c047240e0c1aec33986600ca018142e905690a4313d226584c0893711d6221441e87c50f6c1de83a807130c8a17082c005360a0c12c423c8423079e0e441b5031c05fa0b8016602bc04da0958118820d0388062407d00a8013601f80218031004e00500050000 else 0x43795bb2a9a5351a6624c808c3106d20943f5279eced094d5)
def startsWord (k : Nat) : Nat := startsB0 k
def starts (i : Nat) := ((startsWord (i/64)) >>> ((i%64)*15)) &&& 32767
def sizesB0 (k : Nat) : Nat := (if k < 1 then 0x60060601e0082c02c190342b04c0605815028060541008c160280c0080b0400b02c0c00c0f01c0a0d81c0280a01c0e0340c03c0b0240e020060100205c03038080240d05c100080d044050140801405 else 0x33fe288022009014801440707c4007195)
def sizesWord (k : Nat) : Nat := sizesB0 k
def sizes (i : Nat) := ((sizesWord (i/64)) >>> ((i%64)*10)) &&& 1023
def state (i : Nat) := ((1 <<< lengths i)-1) - (gaps i <<< (lengths i - 111))
def cert : SphinxSeed.BitStream.StreamCert := ⟨77,state,scores,starts,sizes,decode⟩
def ok := SphinxSeed.BitStream.fastOK cert rows 168
set_option maxRecDepth 100000 in
theorem Frame_0 : block fok 0 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_32 : block fok 32 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_64 : block fok 64 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_96 : block fok 96 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_128 : block fok 128 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_160 : block fok 160 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_0 : block geo 0 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_8 : block geo 8 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_16 : block geo 16 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_24 : block geo 24 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_32 : block geo 32 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_40 : block geo 40 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_48 : block geo 48 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_56 : block geo 56 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_64 : block geo 64 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_72 : block geo 72 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_80 : block geo 80 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_88 : block geo 88 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_96 : block geo 96 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_104 : block geo 104 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_112 : block geo 112 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_120 : block geo 120 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_128 : block geo 128 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_136 : block geo 136 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_144 : block geo 144 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_152 : block geo 152 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_160 : block geo 160 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_0 : block ok 0 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_24 : block ok 24 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_48 : block ok 48 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_72 : block ok 72 5 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allFrame : ∀ i < 168, fok i = true := fun i hi => (merge_blocks fok (merge_blocks fok (blocks_all fok 0 32 Frame_0) (merge_blocks fok (blocks_all fok 32 32 Frame_32) (blocks_all fok 64 32 Frame_64))) (merge_blocks fok (blocks_all fok 96 32 Frame_96) (merge_blocks fok (blocks_all fok 128 32 Frame_128) (blocks_all fok 160 8 Frame_160)))) i (Nat.zero_le _) hi
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allTiles : ∀ i < 168, geo i = true := fun i hi => (merge_blocks geo (merge_blocks geo (merge_blocks geo (merge_blocks geo (blocks_all geo 0 8 Tiles_0) (blocks_all geo 8 8 Tiles_8)) (merge_blocks geo (blocks_all geo 16 8 Tiles_16) (merge_blocks geo (blocks_all geo 24 8 Tiles_24) (blocks_all geo 32 8 Tiles_32)))) (merge_blocks geo (merge_blocks geo (blocks_all geo 40 8 Tiles_40) (blocks_all geo 48 8 Tiles_48)) (merge_blocks geo (blocks_all geo 56 8 Tiles_56) (merge_blocks geo (blocks_all geo 64 8 Tiles_64) (blocks_all geo 72 8 Tiles_72))))) (merge_blocks geo (merge_blocks geo (merge_blocks geo (blocks_all geo 80 8 Tiles_80) (blocks_all geo 88 8 Tiles_88)) (merge_blocks geo (blocks_all geo 96 8 Tiles_96) (merge_blocks geo (blocks_all geo 104 8 Tiles_104) (blocks_all geo 112 8 Tiles_112)))) (merge_blocks geo (merge_blocks geo (blocks_all geo 120 8 Tiles_120) (merge_blocks geo (blocks_all geo 128 8 Tiles_128) (blocks_all geo 136 8 Tiles_136))) (merge_blocks geo (blocks_all geo 144 8 Tiles_144) (merge_blocks geo (blocks_all geo 152 8 Tiles_152) (blocks_all geo 160 8 Tiles_160)))))) i (Nat.zero_le _) hi
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allCovers : ∀ i < 77, ok i = true := fun i hi => (merge_blocks ok (merge_blocks ok (blocks_all ok 0 24 Covers_0) (blocks_all ok 24 24 Covers_24)) (merge_blocks ok (blocks_all ok 48 24 Covers_48) (blocks_all ok 72 5 Covers_72))) i (Nat.zero_le _) hi
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cover : ScanFrame 1 pts idx := by
  apply frame_by_area (by decide)
  intro i
  have h := allFrame i i.isLt
  simpa [fok,i.isLt] using h
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count : a 1 = 216 := by
  apply (actual_pair cover (toOld (n:=1) (P:=pts) (idx:=idx) (rs:=rows) allTiles) cert (toRun (n:=1) (P:=pts) (idx:=idx) (rs:=rows) allTiles cert allCovers) true true 75 76 (by decide) (by decide) (by decide +kernel) (by decide +kernel)).trans
  decide +kernel
end KnechtHalf1

namespace KnechtHalf2
open SphinxSeed SphinxSeed.BitStream OMA.S_oeis_a366704 KnechtCover
def loB0 (k : Nat) : Nat := (if k < 1 then 0x23221b1a191817161523231b1a1413121110151b1b14130e0d0c0b0a14140e0d0908070a0e0e0908050403090905040203050502020002020000000000000000 else (if k < 2 then 0x4f4e4d4c4b4a4948535e5044434e4d4c41403f3e3d483a3938374d4d414036353433302f2e37414136352c2b2a292726252436362c2b232221201f1e1d242c2c else 0xb1acb1a6a5a49f9e9da497969594938e8d8c8b8a9384838281807f7e797877767574737e6d6c6b6a756968676661605f5e6a695d5c5b6657565554535e5d5150))
def loWord (k : Nat) : Nat := loB0 k
def lo (i : Nat) := ((loWord (i/64)) >>> ((i%64)*8)) &&& 255
def shapeIdxB0 (k : Nat) : Nat := (if k < 1 then 0xaeadacabaa39383736a9a8a7a6a5302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040302010000 else (if k < 2 then 0xecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b141b0af else 0xa3a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a79faf9f8f7f6737271706ff5f4f3f2f1f0efeeed))
def shapeIdxWord (k : Nat) : Nat := shapeIdxB0 k
def shapeIdx (i : Nat) := ((shapeIdxWord (i/64)) >>> ((i%64)*8)) &&& 255
def rows (i : Nat) := KnechtHalfDictionary.rows (lo i) (shapeIdx i)
def pts : Array Point := #[(40,1),(38,2),(37,4),(37,1),(35,5),(34,7),(35,2),(34,4),(32,8),(31,10),(34,1),(32,5),(31,7),(29,11),(28,13),(32,2),(31,4),(29,8),(28,10),(26,14),(25,16),(31,1),(29,5),(28,7),(26,11),(25,13),(23,17),(22,19),(29,2),(28,4),(26,8),(25,10),(23,14),(22,16),(20,20),(19,22),(28,1),(26,5),(25,7),(23,11),(22,13),(20,17),(19,19),(17,23),(16,25),(26,2),(25,4),(23,8),(22,10),(20,14),(19,16),(17,20),(16,22),(14,26),(13,28),(25,1),(23,5),(22,7),(20,11),(19,13),(17,17),(16,19),(14,23),(13,25),(11,29),(10,31),(23,2),(22,4),(20,8),(19,10),(17,14),(16,16),(14,20),(13,22),(11,26),(10,28),(8,32),(7,34),(22,1),(20,5),(19,7),(17,11),(14,17),(13,19),(11,23),(10,25),(8,29),(7,31),(5,35),(4,37),(20,2),(19,4),(17,8),(16,10),(11,20),(10,22),(8,26),(7,28),(5,32),(4,34),(2,38),(1,40),(19,1),(17,5),(16,7),(14,11),(11,17),(10,19),(8,23),(7,25),(5,29),(4,31),(2,35),(1,37),(17,2),(16,4),(14,8),(13,10),(11,14),(10,16),(8,20),(7,22),(5,26),(4,28),(2,32),(1,34),(16,1),(14,5),(13,7),(11,11),(10,13),(8,17),(7,19),(5,23),(4,25),(2,29),(1,31),(14,2),(13,4),(11,8),(10,10),(8,14),(7,16),(5,20),(4,22),(2,26),(1,28),(13,1),(11,5),(10,7),(8,11),(7,13),(5,17),(4,19),(2,23),(1,25),(11,2),(10,4),(8,8),(7,10),(5,14),(4,16),(2,20),(1,22),(10,1),(8,5),(7,7),(5,11),(4,13),(2,17),(1,19),(8,2),(7,4),(5,8),(4,10),(2,14),(1,16),(7,1),(5,5),(4,7),(2,11),(1,13),(5,2),(4,4),(2,8),(1,10),(4,1),(2,5),(1,7),(2,2),(1,4),(1,1)]
def rankCodeB0 (k : Nat) : Nat := (if k < 3 then (if k < 1 then 0x969f9ea6a5acabb1c0c0c0595863626f6e7b7a8685908f9998a1a0a8a7aeadb3b2b7b6bac0656471707d7c888792919b9aa3a2aaa9b0afb5b4b9b8bcbbbebdbf else (if k < 2 then 0x3e49485352c0c0c0697574807f8a8993c0c0c0c0c0c0c041404b4a55545f5e6b6a777682818c8b95949d9ca4c0c0c0c0c04d4c575661606d6c797884838e8d97 else 0xc0c0c0c0c0c0c0c0c023222a2932313b3a4544504f5b5a66c0c0c0c0c0c0c0c0c0c0c02c2b34333d3c4746c0515d5c686773727ec0c0c0c0c0c0c0c0c036353f)) else (if k < 5 then (if k < 4 then 0x161d1c24c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0141319181f1e26252e2d37c0c0c0c0c0c0c0c0c0c0c0c0c0c0c01b1a21202827302f393843424ec0c0c0c0 else 0xc0c0c0c0c0c0c0050407060ac0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c009080c0b100f15c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00e0d121117) else (if k < 6 then 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0020103c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0 else 0xc0c0c0c0c0c0c0c0)))
def rankCodeWord (k : Nat) : Nat := rankCodeB0 k
def rankCode (i : Nat) := ((rankCodeWord (i/64)) >>> ((i%64)*8)) &&& 255
def idx (p : Point) := rankCode (2*((p.1.toNat/3)*14+p.2.toNat/3)+p.1.toNat%3-1)
def fok (i : Nat) : Bool := let p := pts[i]?.getD (0,0); decide (onFrame 2 p) && idx p == i
def geo := geometryCheck 2 pts idx rows
def tokenBitsB0 (k : Nat) : Nat := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x6fb3c358bfdc35f2920a33a852e8850442fb611195522ab61182a9390b2aad847a69519524c931ad4e55820a9084211c3bc93809c024a982d8be30d52939a555 else 0xb5d642cef1afb1040710e6528a64fa1551c423de11ed49f18482715555599e71064aa0333c5004a32b511c1065685fd9a546e60ab820cad0bfb34d86f18cab58) else (if k < 3 then 0x822005ae14db28f62b8af600adad6e51bc595564621422a5ce7089021c48aea41e90f3cc6faa02886bc41b0b26d8eb2e949b26c6522aaaaaa93631aa5b0b6b5b else 0xa166412ea4de3ac859de35e35053150f2a9005eeee545330731bd51fc813c5098621e2bfac4ed1f26c6fc40a2c88a9884c10de513e44317480ceaa39f2a0c63b)) else (if k < 6 then (if k < 5 then 0x45394f5106ad9a4ef30c673bc97464948771dc771cc83d0e633eb439e927c047bc23da854644180778e650dc23c6fe2d05b55aa645b1fc7b4044d8ee6595c0a4 else 0x463d8a62b8ff37171c029267da763d8b6cd636cd6351d231fc77300000820208802c1628cebc27d10499e90ea210a1a4ef2bc8fab8313e8424cf487511ac6b4a) else (if k < 7 then 0xc0b6ac39e8a99c04945351cd0aa39f0ca2a8196659952788ae9d255445f17d44ef3bc8b2c5c4574e11d230c30a55445f17d44a1291e7089317c5f5144499e559 else 0xc7c955b92367194fa5dd4f35dd76ed3742cdb1cd26d231bece1bd26d231bece1ed7f66d5b75d9b6ed9b4bd0742f8a9370aeb672618c67991ec090337d332cc8b))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x919fe4b8ce39a15e48abcaa15e48abcaa4be318c62ce10802988605791fcc310a99e6193e4b8df0106518a7a6657906299f2665863ac859de35e3508112822db else 0xf63d8f6698de6da3e9d9be4d8df8eb2378de378d639f39c5117c5f5155d7257005e01463eee62d3f4fd3f65d3342d0b42d0743c6b41cdf2cdd29fe67aa6cf9fe) else (if k < 11 then 0x8a7d679ce288be2fa897eabae4ae00bc028c7ddc3795500f11551c50af2aaf2a33f4e1ad0af2bc8a73717b8a7d9f69c8fb3eca31bc6f1bc6b1cca2902bbdc638 else 0xb96684af29c77290750d0af2bc8a73717b8a8999e9c8cf3bcef45dab56d3f46c9f1aca2902bbdc3798e378de6398e77b0699a2e798df523f8fe4d93e840e641a)) else (if k < 14 then (if k < 13 then 0x6b77126d231becee19ca31ccb3445666a85b48720d612b3243906627197659906298ae59a12cc795948b21c831e48c78d771571cacc90e41989c65d966418a62 else 0x88e0760d5749c832bc532b8bd220d6750d072bc7b14cae247c43796eaaa85d96e6d9af0558a863fcc80dea51e86f83321ee06848d9c750ca15e48abcad98b5ad) else (if k < 15 then 0xad59545714d3ccf327f1ca26e3179312abc778e650c62dd437f1294579914e6e2a425b5adda3bc731af8af6953ccf327f1ca26e3179212abd0c9674bcf33cd23 else 0xf3229cdc5504b6b5bb4a1cb18484515c534f33cc9fc7289b8c5e504aaf1de399431f0496b5ab2147b1ec571ed4af15c579914e6e2a625b5adda3bc731af81cb5)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0xbe7d946298ee416e62bc5b2208a298a6821d750493740b6728579a8082f417aa669a61ecd3280517d44ab1ee0d298e7597e498c6358d62487125394f515e2b8a else 0xc833138cbb2cc8314c572cd0906538f6611c91ce5b95e3f98398deaa6cf9fe33f4e1cd5904599662f8a62fa9c35eac33a9ce5b96e2fa96cbb3eb7ab68d9be5b8) else (if k < 19 then 0x6a08138d495516d48716d45f7245795e5593e4f8e669e204e71b05f483904418ae599e2444af599aa16d21c833c49864f92e37c050e641971cb0aaaaa8159921 else 0x3fd4f2bd4f2bc770bae6b5a8687a1e9da7687a0e3ff1505714cc14d05790e3f984e0feba524aa15e4c411788bd398a48545c588b517cbf99526f4539363799f6)) else (if k < 22 then (if k < 21 then 0x5ed5b75dbf69dab50d1742ce3a8650af2455e56cc5ad6b5bb09e679a4711c0ec1aae93ac6978c7c53e97753cd775dbb4dd0b36d1738c654ed0743e595274dd07 else 0xb32aa9e67993f8e75372bc3495534fa0926e817b4a67966559062f9c687966559062f8ef371c66b9af2c90735cab2be611062ff126d2345ce31bece1ee06edbb) else (if k < 23 then 0x7ae555e578af28c532b88ee02a149417959291e45f1764991e4591e319d661976458b62f976a75961cc730066711c762308732954539b8a3496d6b76916c192a else 0xa7924b98fd2115ad6ed12ec92e29c771dc83594e53c22aa0bd8c60a7c0eec92e17fa695592a857931045e22f4e80ccc21de6e15c83419741922cca29a1e2aa8e))) else (if k < 28 then (if k < 26 then (if k < 25 then 0x322fa55a4ff33d5367cff48cff25c671cf553cf08a22414d991c4231963bd50e14d4a71dcaa8891467b3462906872aba5e9cd4e29a4579062f9463d9466998a6 else 0x3415e438fe61383fae8731cd5115e5794aa15e4c411788bd398e48545c588b517cbf995287b1fca39b8ab37cb38421a82659de5dcdc43b621ee0515d4ee9a545) else (if k < 27 then 0x8c210d414c318cf323f1caaa6391e31b3222cc769c65e947a392f2517da70be30c5485314d19548316c53e2bca1086a09f66be395545fe25d51fe05415c53305 else 0x19fa70e65117c5511560941e82bafca080586210c7ce086541c7b1dc7f31e18cc741cfc25c6f49726f4a4597219548316c53e25cadc4574d90ff000aa88be2fa)) else (if k < 30 then (if k < 29 then 0xa346323fa231c4232ca3aba741a045916418a6518f639d5022c85d916b22e22cc82a5523da231b821fc579948a39ac8b9b16948fd25595644955291c55367cff else 0xfd3341cd72acaf1cf553c2fccc49811066b8fe39a14b72dc872df8558bf331282a42f07f37ca20e654154001463d8e754061cd6cc5ad6b5b94a5e16aa7a0533c) else (if k < 31 then 0x48aeaa96e5b90e5bf0ab2268955e0fe6f94442bc915795b316b5ad6e2cc7b816093f28045380312a8ae2b7be3b8be236dd935bd0b36caf1967d773fdff78d5f3 else 0xe6b9c639eaa7b932418915de2a96e5b90e5bf0ab22648655783f9be511d91c7662d6b5adc3dc0a52e94ff33d5367cff48cff25c6743cdb35cb31cf553dc9a230)))))
def tokenBitsB32 (k : Nat) : Nat := (if k < 38 then (if k < 35 then (if k < 33 then 0x518def4b1a55fd233ecc724c732b8876a5028aea7687f1fc7f39f0f0ca73f0ffc5b8be2ff4d606515c6b1ae510d635816b5b94a5d29fe67aa6cf9fe919fe4b8c else (if k < 34 then 0xd6b5bb0c3218f9b90ca89a0e7195e6b9563d8b6d1a1466998a5ad6b5bb8a335c5b68976ddbc6c5b06aba568fa4691a3e7d98e4b927d1e95ad6ed12e96fc398ce else 0x54093bd1f30cef2ec931bfac1ff8b7b07349b48c6fb387b81422ba9d674d29363b8a64e6890ef28b043f41935ca316da15fc49b48c6fb387b81a15432e8acc5a)) else (if k < 36 then 0x91579538cafb316b5ad6ec2aa29cdc51ef4558f6ea6e22f2aaaa8a737147bd1563dba9b88bcaaa839a631f106e88f20c572df8eace194a71ec5715c5715d415f else (if k < 37 then 0x17a731890a8b8b116a2f97f32aa1ace9da1e6d8f654ddc41c153d661e5202fd83344a611462ba9d077a909202006f1adc32b8825591424aaf07f37ca23b242bc else 0xa2fb4e17cb16979ca8b629f15c50843504fb35f1caaa2ff12e83a567f9a64fe159843ff1505714cc14d05790e3f984e0feba524a887f1fc7f1ed542bc98822f1))) else (if k < 41 then (if k < 39 then 0xe34fa292d2517da70be47a1e4db36bf9f66793e418b629f15a50843504fb35f1caaa2ff12f2bcbf23c8735c3735c36ffbb69ba5e839a6699fe7f9a665f4625c4 else (if k < 40 then 0xc5b3125c9bd0ae459325548316c53e24c9e22bb028a222a62129c7b3155117c5f518421a82986319e647e39554c723d2f3fccb32c9f18f095880e6b6711663b4 else 0x3a0f3490736c7b1ec7b1dcc18ccb31d30d1dc5b49726f4a459225548316c53e2489e22ba6c955117c5f518421a82986319e647e39554c723d2f32ccb31d30d1d)) else (if k < 43 then (if k < 42 then 0x3bc6bec43a4c8ae822a38aa6cf9fe33f4e1cea791cc9f8156998fe50d6b7146a83f126d2338c6fb387b81a11c750cba242ecc5ad6b5bb0c324bc63e6e4718ca8 else 0xbc6afa66819c65794e518ee50df0543b1b2cb20a8a73714d735cd72bcbfd2aa799e64fe39d4dcaf00000aaa839a7d6469bb0bda541cd72accfe50c7fa04f590b) else (if k < 44 then 0x13ca071a46bb9feff else 0x0))))
def tokenBitsWord (k : Nat) : Nat := (if k < 32 then tokenBitsB0 k else tokenBitsB32 k)
def tokenBitsAt (j : Nat) := let i:=j/512; let b:=j%512; ((tokenBitsWord i) >>> b) ||| ((tokenBitsWord (i+1)) <<< (512-b))
def decode (j : Nat) : Nat × Nat := let u := tokenBitsAt j; (if u.testBit 0 then (if u.testBit 1 then ((u >>> 2) &&& 255, j+10) else (0, j+2)) else (if u.testBit 1 then (if u.testBit 2 then (if u.testBit 3 then (1, j+4) else (if u.testBit 4 then (2, j+5) else (if u.testBit 5 then (10, j+6) else (5, j+6)))) else (if u.testBit 3 then (if u.testBit 4 then (3, j+5) else (if u.testBit 5 then (16, j+6) else (18, j+6))) else (192+((u >>> 4) &&& 127), j+11))) else (if u.testBit 2 then (if u.testBit 3 then (if u.testBit 4 then (8, j+5) else (if u.testBit 5 then (14, j+6) else (19, j+6))) else (if u.testBit 4 then (if u.testBit 5 then (if u.testBit 6 then (13, j+7) else (12, j+7)) else (11, j+6)) else (7, j+5))) else (if u.testBit 3 then (if u.testBit 4 then (15, j+5) else (9, j+5)) else (if u.testBit 4 then (4, j+5) else (if u.testBit 5 then (17, j+6) else (6, j+6)))))))
def lengthsB0 (k : Nat) : Nat := (if k < 1 then 0x9393939393938d8989898989898982827e7e7e7a6e6e6e6c6c6c6c6c6c6a6868676762626260605d5c5a5757575756545453535353535252524f4f4f31252115 else 0xbbbabaababababababa4a4a49c9c9c9c9c949393)
def lengthsWord (k : Nat) : Nat := lengthsB0 k
def lengths (i : Nat) := ((lengthsWord (i/64)) >>> ((i%64)*8)) &&& 255
def gapsB0 (k : Nat) : Nat := (if k < 1 then 0x3b867047007005001000000000007f87b033001001001000000000007f87f03f01e00c00000000000000ff9ff10f00f00f00500000000000ff9ff1ff0ff03f00e00400000000ff9ff1ff0ff03f00f00f012000007f87fc3fc3fc3c030000000000005fc0fc0fc07402403004000000005fc0fc0fc07c03c03c04800000007d83c01c00c010000000000000007e43c000000000000000000000007fc3fc0fc07c0fc13c04800000007fc3fc1fc0f41240300400000000fd8fc07c03404000000000000000ffe7fe3fa3e63880000000000000ffe7fe3fe3fe3f800000000000007fe1fe07a00200000000000000007fe1fe07e00000000000000000007fe1fe07e01c01802000000000007fe0fe07e03800000000000000000d7c03c0300000000000000000000ffc3fc1f00c00800000000000000ffc3fc3b030040000000000000007ff37f07400000000000000000007ff3f83f03e078060100000000007ff3ff03400000000000000000007ff3ff1fc0f00e010000000000007ff3ff3b430040000000000000007ff3ff3bc33046010000000000001ffcff070000000000000000000007f73ce31000000000000000000007ff3fe3f000000000000000000003ff3c1b0100000000000000000003ff3f2300000000000000000000000ff01c00c00800000000000000000ff03803004000000000000000000ff0bc13c048000000000000000006fce710c008000000000000000007fcfb110000000000000000000000ffe7f0c00800000000000000000078a71320400000000000000000000000000000000000000000000000001f00e008000000000000000000003b03204000000000000000000000bb13206018040000000000000000bf13e048000000000000000000001f00c010000000000000000000001fc0f008000000000000000000003f03c050000000000000000000001ff0fe0800000000000000000000274000000000000000000000000027e03c07018080000000000000003fd3f048000000000000000000003fd3f0781e0703040000000000001fe8fc08000000000000000000001ff0fc0f818000000000000000001ff8ff0e8000000000000000000003f100000000000000000000000003f138060100000000000000000003f33c4781800000000000000000000000000fe7e3c3000000000000000000000000f4c00000000000000000000000000fcb000000000000000000000000000018400 else 0x20000000000000000000000000000000000000000000000000000000e71c3838180400000000000000007c3c3605803003001000000000007c3c3c0600000000000000000000fcfc7c1e03803001000000000000fcfc7e1f81f00f00700300200000fcfc7e1f83f03f01500000000000fcfc7e1f83f03f01f00f00e00c017e1f00c008000000000000000000fe7e1d0300200000000000000000fe7f1ec3c83c01800800000000007f1fc3f81f80f8068008000000007f1fc3f81f80f8078000000000007f1fc3f81f80f807807006008000ff3fc7f87f83f80e804806008000ff3fc7f87f83f80f8078078090003d030018008000000000000000000f81b013001001001000000000001f81f00f00f00d00900c01000000)
def gapsWord (k : Nat) : Nat := gapsB0 k
def gaps (i : Nat) := ((gapsWord (i/64)) >>> ((i%64)*112)) &&& 5192296858534827628530496329220095
def scoresB0 (k : Nat) : Nat := (if k < 1 then 0xc00000000000410000000000000000000000c30000000410c10400000410c00000820410000030c0040041 else 0x7e9200200000006000000000000000)
def scoresWord (k : Nat) : Nat := scoresB0 k
def scores (i : Nat) := ((scoresWord (i/64)) >>> ((i%64)*6)) &&& 63
def startsB0 (k : Nat) : Nat := (if k < 1 then 0x33445f1891f11cf234e45fc7f50fcb1ed83ce077d0e961cce38f47000d6b19c831b86120bb9161a2a6450e09d91328253047008cb10fc210040607d30f281cb837806ab0cfc1948316857a0aae14ac28384cd094e12541df038406e80d4019782d604f408ac0f881c103460644040005c0096007c0050000 else 0x89c4c1ad7732e6255aea99d41a27614c788a75129a0613e2e75d4e1e9c1e379c6d00d4599f3)
def startsWord (k : Nat) : Nat := startsB0 k
def starts (i : Nat) := ((startsWord (i/64)) >>> ((i%64)*15)) &&& 32767
def sizesB0 (k : Nat) : Nat := (if k < 1 then 0x2c483a80e03c0f11c03028070200a0280501822054140280f0501604c0702c0704c0202c0b0180b02c190380902c06018200180701408018030c809014070141c054140240802002114050100601805 else 0xb73350d81d2980b140150e884028520ec490f0030201207020)
def sizesWord (k : Nat) : Nat := sizesB0 k
def sizes (i : Nat) := ((sizesWord (i/64)) >>> ((i%64)*10)) &&& 1023
def state (i : Nat) := ((1 <<< lengths i)-1) - (gaps i <<< (lengths i - 113))
def cert : SphinxSeed.BitStream.StreamCert := ⟨84,state,scores,starts,sizes,decode⟩
def ok := SphinxSeed.BitStream.fastOK cert rows 192
set_option maxRecDepth 100000 in
theorem Frame_0 : block fok 0 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_32 : block fok 32 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_64 : block fok 64 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_96 : block fok 96 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_128 : block fok 128 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_160 : block fok 160 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_0 : block geo 0 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_8 : block geo 8 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_16 : block geo 16 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_24 : block geo 24 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_32 : block geo 32 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_40 : block geo 40 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_48 : block geo 48 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_56 : block geo 56 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_64 : block geo 64 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_72 : block geo 72 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_80 : block geo 80 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_88 : block geo 88 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_96 : block geo 96 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_104 : block geo 104 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_112 : block geo 112 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_120 : block geo 120 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_128 : block geo 128 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_136 : block geo 136 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_144 : block geo 144 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_152 : block geo 152 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_160 : block geo 160 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_168 : block geo 168 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_176 : block geo 176 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_184 : block geo 184 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_0 : block ok 0 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_24 : block ok 24 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_48 : block ok 48 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_72 : block ok 72 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allFrame : ∀ i < 192, fok i = true := fun i hi => (merge_blocks fok (merge_blocks fok (blocks_all fok 0 32 Frame_0) (merge_blocks fok (blocks_all fok 32 32 Frame_32) (blocks_all fok 64 32 Frame_64))) (merge_blocks fok (blocks_all fok 96 32 Frame_96) (merge_blocks fok (blocks_all fok 128 32 Frame_128) (blocks_all fok 160 32 Frame_160)))) i (Nat.zero_le _) hi
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allTiles : ∀ i < 192, geo i = true := fun i hi => (merge_blocks geo (merge_blocks geo (merge_blocks geo (merge_blocks geo (blocks_all geo 0 8 Tiles_0) (merge_blocks geo (blocks_all geo 8 8 Tiles_8) (blocks_all geo 16 8 Tiles_16))) (merge_blocks geo (blocks_all geo 24 8 Tiles_24) (merge_blocks geo (blocks_all geo 32 8 Tiles_32) (blocks_all geo 40 8 Tiles_40)))) (merge_blocks geo (merge_blocks geo (blocks_all geo 48 8 Tiles_48) (merge_blocks geo (blocks_all geo 56 8 Tiles_56) (blocks_all geo 64 8 Tiles_64))) (merge_blocks geo (blocks_all geo 72 8 Tiles_72) (merge_blocks geo (blocks_all geo 80 8 Tiles_80) (blocks_all geo 88 8 Tiles_88))))) (merge_blocks geo (merge_blocks geo (merge_blocks geo (blocks_all geo 96 8 Tiles_96) (merge_blocks geo (blocks_all geo 104 8 Tiles_104) (blocks_all geo 112 8 Tiles_112))) (merge_blocks geo (blocks_all geo 120 8 Tiles_120) (merge_blocks geo (blocks_all geo 128 8 Tiles_128) (blocks_all geo 136 8 Tiles_136)))) (merge_blocks geo (merge_blocks geo (blocks_all geo 144 8 Tiles_144) (merge_blocks geo (blocks_all geo 152 8 Tiles_152) (blocks_all geo 160 8 Tiles_160))) (merge_blocks geo (blocks_all geo 168 8 Tiles_168) (merge_blocks geo (blocks_all geo 176 8 Tiles_176) (blocks_all geo 184 8 Tiles_184)))))) i (Nat.zero_le _) hi
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allCovers : ∀ i < 84, ok i = true := fun i hi => (merge_blocks ok (merge_blocks ok (blocks_all ok 0 24 Covers_0) (blocks_all ok 24 24 Covers_24)) (merge_blocks ok (blocks_all ok 48 24 Covers_48) (blocks_all ok 72 12 Covers_72))) i (Nat.zero_le _) hi
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cover : ScanFrame 2 pts idx := by
  apply frame_by_area (by decide)
  intro i
  have h := allFrame i i.isLt
  simpa [fok,i.isLt] using h
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count : a 2 = 144 := by
  apply (actual_pair cover (toOld (n:=2) (P:=pts) (idx:=idx) (rs:=rows) allTiles) cert (toRun (n:=2) (P:=pts) (idx:=idx) (rs:=rows) allTiles cert allCovers) true true 82 83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)).trans
  decide +kernel
end KnechtHalf2

namespace KnechtHalf4
open SphinxSeed SphinxSeed.BitStream OMA.S_oeis_a366704 KnechtCover
def loB0 (k : Nat) : Nat := (if k < 2 then (if k < 1 then 0x23221b1a191817161523231b1a1413121110151b1b14130e0d0c0b0a14140e0d0908070a0e0e0908050403090905040203050502020002020000000000000000 else 0x4f4e656559584d4c4b4a5044434e59594d4c41403f3e3a3938374d4d414036353433302f2e37414136352c2b2a292726252436362c2b232221201f1e1d242c2c) else (if k < 3 then 0x8e9a998d8c8b96858483828e8e8d81807f7e7978777682828e8e8074737e6f6e6d6c6b768282696867666564636261606b76685c5b6665645958575655605150 else 0xe1dce1d6d5d4cfcecdd4c7c6c5c4c3bebdbcbbbac3b4b3b2b1b0afaea9a8a7a6a5a4a3ae9d9c9b9aa59998979691908f))
def loWord (k : Nat) : Nat := loB0 k
def lo (i : Nat) := ((loWord (i/64)) >>> ((i%64)*8)) &&& 255
def shapeIdxB0 (k : Nat) : Nat := (if k < 2 then (if k < 1 then 0x7ebf1f6ab550e470371b2a550a753294602f170b4582b150a4502713094482311084401f0f074381b0d06430170b054281309044200f07034180b050241007030140803010040000 else 0x97cb9a4d296cb2572a94ca24f2692c918ec691c8a43208fc7a3b1c8dc6a33188bc5a2b1489c4a231087b221d0d8642e15098441d7ebe5eaf20d058240e0501802d166b258905fefe) else (if k < 3 then 0x7bbd8e672389c0df5cadd6ab358783bddced763aeaf56aad52a752a8b8dc4e17037ea14fa7536994ba55269147a35168943a1506813f9f4f6793b9d49273389bcda6b3499cca6330 else 0x51a9146a250a813e9e4ea71369a4ca612e964aa51269248a411e8e46a31168a44a210e8642a11068240a00fe7e3e9f0f67a3cbe9f2f8))
def shapeIdxWord (k : Nat) : Nat := shapeIdxB0 k
def shapeIdx (i : Nat) := ((shapeIdxWord (i/64)) >>> ((i%64)*9)) &&& 511
def rows (i : Nat) := KnechtHalfDictionary.rows (lo i) (shapeIdx i)
def pts : Array Point := #[(46,1),(44,2),(43,4),(43,1),(41,5),(40,7),(41,2),(40,4),(38,8),(37,10),(40,1),(38,5),(37,7),(35,11),(34,13),(38,2),(37,4),(35,8),(34,10),(32,14),(31,16),(37,1),(35,5),(34,7),(32,11),(31,13),(29,17),(28,19),(35,2),(34,4),(32,8),(31,10),(29,14),(28,16),(26,20),(25,22),(34,1),(32,5),(31,7),(29,11),(28,13),(26,17),(25,19),(23,23),(22,25),(32,2),(31,4),(29,8),(28,10),(26,14),(25,16),(23,20),(22,22),(20,26),(19,28),(31,1),(29,5),(28,7),(26,11),(25,13),(23,17),(22,19),(20,23),(19,25),(17,29),(16,31),(29,2),(28,4),(26,8),(25,10),(23,14),(22,16),(20,20),(19,22),(17,26),(16,28),(14,32),(13,34),(28,1),(26,5),(25,7),(23,11),(20,17),(19,19),(17,23),(16,25),(14,29),(13,31),(11,35),(10,37),(26,2),(25,4),(23,8),(22,10),(17,20),(16,22),(14,26),(13,28),(11,32),(10,34),(8,38),(7,40),(25,1),(23,5),(22,7),(20,11),(14,23),(13,25),(11,29),(10,31),(8,35),(7,37),(5,41),(4,43),(23,2),(22,4),(20,8),(19,10),(11,26),(10,28),(8,32),(7,34),(5,38),(4,40),(2,44),(1,46),(22,1),(20,5),(19,7),(17,11),(11,23),(10,25),(8,29),(7,31),(5,35),(4,37),(2,41),(1,43),(20,2),(19,4),(17,8),(16,10),(11,20),(10,22),(8,26),(7,28),(5,32),(4,34),(2,38),(1,40),(19,1),(17,5),(16,7),(14,11),(11,17),(10,19),(8,23),(7,25),(5,29),(4,31),(2,35),(1,37),(17,2),(16,4),(14,8),(13,10),(11,14),(10,16),(8,20),(7,22),(5,26),(4,28),(2,32),(1,34),(16,1),(14,5),(13,7),(11,11),(10,13),(8,17),(7,19),(5,23),(4,25),(2,29),(1,31),(14,2),(13,4),(11,8),(10,10),(8,14),(7,16),(5,20),(4,22),(2,26),(1,28),(13,1),(11,5),(10,7),(8,11),(7,13),(5,17),(4,19),(2,23),(1,25),(11,2),(10,4),(8,8),(7,10),(5,14),(4,16),(2,20),(1,22),(10,1),(8,5),(7,7),(5,11),(4,13),(2,17),(1,19),(8,2),(7,4),(5,8),(4,10),(2,14),(1,16),(7,1),(5,5),(4,7),(2,11),(1,13),(5,2),(4,4),(2,8),(1,10),(4,1),(2,5),(1,7),(2,2),(1,4),(1,1)]
def rankCodeB0 (k : Nat) : Nat := (if k < 4 then (if k < 2 then (if k < 1 then 0xf0f0f071707b7a878693929f9eabaab6b5c0bfc9c8d1d0d8d7dedde3e2e7e6eaf07d7c89889594a1a0adacb8b7c2c1cbcad3d2dad9e0dfe5e4e9e8ecebeeedef else 0xf0f0f0f0f0f0f0595863626d6c777683828f8e9b9aa7a6b2b1bcbbc5c4cdccd4f0f0f0f0f065646f6e7978858491909d9ca9a8b4b3bebdc7c6cfced6d5dcdbe1) else (if k < 3 then 0xf0f0f0f0f0f0f0f0f0f0f041404b4a55545f5ef0f0f0f0f0818d8c9897a3a2aef0f0f0f0f0f0f0f0f04d4c575661606b6af0f0f0f0f0f0f099a5a4b0afbab9c3 else 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f02c2b34333d3c4746f0515d5c686773727ef0f0f0f0f0f0f0f0f0f0f0f0f036353f3e49485352f0f0f0697574807f8b8a96)) else (if k < 6 then (if k < 5 then 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f01b1a21202827302f393843424ef0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f023222a2932313b3a4544504f5b5a66 else 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00e0d121117161d1c24f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0141319181f1e26252e2d37) else (if k < 7 then 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0050407060af0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f009080c0b100f15 else 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0020103)))
def rankCodeWord (k : Nat) : Nat := rankCodeB0 k
def rankCode (i : Nat) := ((rankCodeWord (i/64)) >>> ((i%64)*8)) &&& 255
def idx (p : Point) := rankCode (2*((p.1.toNat/3)*16+p.2.toNat/3)+p.1.toNat%3-1)
def fok (i : Nat) : Bool := let p := pts[i]?.getD (0,0); decide (onFrame 4 p) && idx p == i
def geo := geometryCheck 4 pts idx rows
def tokenBitsB0 (k : Nat) : Nat := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x689c4e3908147000010bb011fe7d4cb452becb3df90ba49e594912957bc5be13dcf041ce728d5e618f19fb7ffffbe3322c974c32cffff6a1bfda8f73fccfff6f else 0x1f7fd28d25daa34d7fdcd91244da69c385c2c89030fcf3e2ebccfcdbed5fed94e8bc14177fdb667800fff6dbd7010eeff6d886c04691489a56affd828465d29d) else (if k < 3 then 0x89f6102c30abf997cfa27dec60bf1a07d16f986cb68b1d92d361afd708b81419571606da7964501c7279453a2cc3a05ca61128cd02e5308942cf27679d33555d else 0x4ff60d364cd82296bcdb7fdd64b094a9a4428f7769b8d667b55aad55d37d96ff967f9ac51cb27d6caf4f26df3e89f610342d57fffb7838f6aae4ea65fd469f3e)) else (if k < 6 then (if k < 5 then 0xebbdbcfb16d947ffccbe99ca89dc446cdd4ab5fcfb727533b7a04faed56a36ca189ddda914a9b371319da8418659409f6c11eeef67c674feef6081c4925692 else 0x3ae42c0c7410cf6fbbca22d02a5549d4eb90b288b40a9552211d7121f555d3ff011fe593f091ffb253a7194d7623a5aace62a243ca390b8fc9c154587e4a0aa5) else (if k < 7 then 0xa0fa2cc5432399c0df74b55d2d567315389a6c318dfa8daa4b408e265b0c273628a84eb92054aa9108ebaa4bc0b6d525c05b0187bfcfb10cd6f288b40a955275 else 0x77fccdcca273873c7d179b7d6bb2c9e2a61e3c543c193785f8a39d4ea9651548bd4d667ac94e9a6aab2ce511766511622367d9383e8b101b573cbb522951e364))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x5d026a3e190f8623e228c9526e0a3dda18c952540a3ddf517aaa50beb67d3ce625191cce06fba5aae96ab398a9c4d3618c6fd47d1622316b0b3c9d7e709c09f2 else 0xff3cbe304bbf3e8bff3c89f79f443205e51cea75171f945522c600bca39d4ea2c3f28aa4590811e34f8f0a565e3a295978e0a565e620c0086df50907e7a0a465) else (if k < 11 then 0xc856ab570b7602fd4e03a32ae7832c9f7409d5cf37a65320e3ff1264c3adc3bf9ce51ab909769a68e49e66e5d3241d3b8a365ccd37c391bad452f311b7f90bf else 0x17b55023e354ef0bf14717cb602d564965642e0fe8ba593e9e4b2b80ba593e9e65b11480c3ff0e1eed74c361392c828e47136ad56ab570dc65b216aaa4a2f95)) else (if k < 14 then (if k < 13 then 0xeb4b633e8cf48974bab6943a655ff3e9e840e590b56a44ba5d5b76ae5087ef178a74ea6207940e6239f6094679445a054aa93a9d7211b4ee7fff995024035494 else 0xb30bb3382511f96a511fb8bcddaec7b389ece26db4952a74dbf8eb67f88e0716a421ea14eb4066b407ad67c454296a371f0158b6552c81e661919967cbba376f) else (if k < 15 then 0xc4d277b7880d97cac3df9dce158151fa77cec9f9b4ca270e138f7c357ae55ab58a7abd543670c6d0517c8d40a072cf97746edfd696c67d19e912e9756d62812c else 0x9271711e323fcef19065d02e530894714995733ffe7c361ae586a3602816a9f7fa690e03fa6a9f4ce29048cf3948242a28932ae2f28e753a8a8fca2a916a14c9)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x62b146ac44d9561fe51cb70b851a2574a564fa33ffe7b3186b6602d55aa050251a284f271b1e6c1e2181ad58c0d02686bc4db63d47dfeb7f0180b6602817a9d5 else 0xa13cea9c6c6d9e63056cb350ab6a13afe6dd3b25389d47dc9b983e9f723ee8d46b60711fd25666160adac4b2592caf4ddc9c3e8b3ea83429e4b37651ca3973fd) else (if k < 19 then 0xb48a372ddac55ea34ba615eadc00ab163924f9d01871f12f0feb78d954f568bfaf216df5b7d062a2febb1f3df4f78bfaf6ffaff389abffebf1b09d38a5fbf1a0 else 0xdff8a9d776b09389d4b1409f5786d154a84f2512a9f6ea79d42a6fe05fd763e7be9ef569d4e2ad7d0752f57473bac2ee9146ae8da2a9509e4a2553edd4f3abf5)) else (if k < 22 then (if k < 21 then 0xd02160286c6d7c890c08da5282b0c38c2c1cb3b5885848efa7714434244dafb288bfcfba0434623ad123892be617bfaf26c91a5839696b90d1925f4ee289f727 else 0xa9fe757eb65d2eada5748b057ab5429451a598205dc9bb4c2b75ef53f1ceeb0bb9f8ceb925b754ff3abf5b2e9756d2ba4582b958a2502550b08932bd9445fe7d) else (if k < 23 then 0x979e82e5f82e4ea44975e317ab639dd617748a356c6c54ea54da96438ec679d5fada451b96ed62af51a5d30af56ca393769856ebdea8039dd61774019d724b6e else 0xcd757f5ffca5a02966ade163fd2a5e740634866b153a75700d968aa503fd3ca13c9c6c7b230abb70a0dbeb55c01e3d65cad5b2d5d6e2561d618fdc9e36fab4c7))) else (if k < 28 then (if k < 26 then (if k < 25 then 0xca3753cf26549e735d5b7d7ffff946ea79e4ccd929e735d5b7d7ff98b41d4e265b0c27327f946ea79b0fe73946221ffbc5e29d3ab35d5fd1b0ffff28dd4f3320 else 0xb3657ffc508c0d950ff946ea79e4ca93ce6bab6fafff8cff946ea79e4ca93ce6bab6fafffff28dd4f3c995279cd756df5ffffe51ba9e7932a4f39aeadbebffff) else (if k < 27 then 0xdff28dd4f3c999b253ce6bab6fafff9ec35cb1816a898cc361bf946ea798e07ef178a74eacd757f5ffcf61ae58a0b544a5028edffa04b251a6ca1e79e33dbf5 else 0x950b95c2b544cb844ac4fad939092c6d339fe6f4ea3828ac67fa04b251a68e3a655d54244ba5d5b76ad5e79e33d974a2242fd7ffb6542dd5aca0950d950c661b)) else (if k < 30 then (if k < 29 then 0x4ba5d5b79e78cf65d28890bf5ffed950ba5b3eb376e4a9c76ae792cffe6f4ea40ffd025928d3481d32ae97990dbfc85a44ba5d5b79e78cf7b14caf548d95ffed else 0x4caba5e6a103e42d225d2eadb85e79e33dec57abe623657ffb6543196c9c816d5cf3f9ece2f8dfe6f4ea607dfe812c9469a603532aeaa12f30081f21671c8624) else (if k < 31 then 0xba9e63a1fbc5e29d3ab35d5fd7ff498cb95c2818ca07f28dd4f3208fde2f14e9d59aeafebff58a04fb7986ad5b281dab9e4b297fe6f4ea484bff40964a34d247 else 0x6df5ffeb1409f5b2a1fd4dc3961fa99c7243f51f62c384fa7d2f075c9fe51ba9e683f9ce5192c6f178a74eacd757f4683ffa2c55c2b13e9f4a3282330d40fe51)))))
def tokenBitsB32 (k : Nat) : Nat := (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 0xd1a592aa372cf97746edfd696c67d19e912e9756c5ff45d17322544661a81ff28dd4f3c999b253ce6bab6fafffa4c65cae140c6503fe51ba9e7933364a79cd75 else 0x94a9a44cac7bcba5528ef178a74eac57565f4c014a7140ffffa9c2d63ce819f9c823d5aa9fe9e80c055b91946d08d40e59f2ee8ddbfad2d8cfa33d5a912e9756) else (if k < 35 then 0x85c28d12ba52b27d258f6cad5028128d1527549e7be681b7f5328eb930a9389b5524032291b555a552add946ea7b0040ff39ca33b573ac50af1caa7d66dd64b0 else 0x184b654ae156a30a7dd5fd86dec57e8d40a28f4602dbfd225d2eadfedc19c7ffade296124112812c884228edfa9e7507579e5305839fed958ac51ab112b82c1b)) else (if k < 38 then (if k < 37 then 0x62feb10d5f55f427b6db1b59272472eadaa4f291bd4a5de7feb2f4f26da7aa52fff5a974a2511217cde6baa9e7562feb7dff5fd3eff28ab69f9756d527948df1 else 0x8890be67bdaea4bceadf4559dd75c796ae47de5d5b549e5237b860ad9569e5c81c4e29295eec37022246cd50e5eb412a965b19eb52e944a2242f9ab7aeafde75) else (if k < 39 then 0x2241b74e9953b4604a40a94f396c71d3b25389d47dc9e65129e46651295a59f5a14cc617e91cbfcecc2fcfb72e4ebf2d70ad4bb0556ff4a128966ea7ad4ba512 else 0x6711be6160adfcc602d5791b5d9944a36d9d4f83af39ca7e9b613916eaa4e2e95ae59944a781d6e616a816a964a2516a955c85340a04aab5a6f01e79e33dc08b))) else (if k < 44 then (if k < 42 then (if k < 41 then 0xac7c287785f8a3f016ab6592ad2a956eca3753d7c207f9ce519c2b5b0da6a2e170d66eb7592a64db664257974aa51de2f14e9d58aeacbe97c264da81ffe85adf else 0xa3c9e5237c3828f5811a92932b520809747f5bc6caa7ab4c7978bab79d103ceb61d4eba46203d9c65d235619281a690b25528956e58a250251a0903e67a0fc0e) else (if k < 43 then 0xfd1a81431e8805b7fa44ba5d5b58fcd61b421bab166d2c5b2d166b503aa5f84c452d9f8c95369944ae197e8f27948df141b2a538d363a10cdaeea6c8a05ffbd8 else 0xd96a0de1b3fd204a2959c00a3c9e5237b15d2bd48986cc5807abb57a8962a46c03b57a89b1089b1089940d9529c69c1d066b354406a7dd5fd86c5fd7ffd7f11a)) else (if k < 46 then (if k < 45 then 0x24ea6d549d4dac20dce739465509b5dc7e9dfd4a5b0c81409f50a7d2addc70ae4fa2ffcfab5a00f19da840ad4f4e078cec42056a990d9529c69d1d18a5eb95ba else 0xca8136e77467e6611ff3f4ca54da6d369a4ed426db2ca175628972a04ab459dc0854ba9f659fea52f1c2b942a94fa2ffca25128e4b52a9f5730d72d05bab13ea) else (if k < 47 then 0xda906da4e9c63bb39a149d32a53a71689c679f7bc4c35910fc4c6b7fee970b65aa73354a9d369c79b32e6852967c18cf70aa50352103929e75669d59a753cba5 else 0x289d4f3e51f9f9d45128890bfce739ca74f9aeaa79d47df21536a67d2ae5b7597d79a51a7d3c1e7c28fbff56d35af3f59c56a44ba5d5bf9ec25b2a5529e7f1c6)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 0xdf21536a67d2ae5b7597d79a51aad3e9d8f3b1928fbf88c15c2ad6aaa7d5b4d6bcfd671225d2eadfc254aa5530fa9957570912e9756f254a4667c0b3e5949f66 else 0x1549e72295503ea655f22b056a84fb90e29244ba5d5bc952919e852cdde511790b3e5949f667c513a9e7ca271c9f5867cfcea28944485fe739ce579aeaa79d47) else (if k < 51 then 0xae4fb232e5d9f08960a94da92458292bfa20d14efe31c73e9c5252bd9d4f19d104c895b069c3b8503481a29dfc64e99529d38b44e3647b6a748132256c1a70ee else 0x2813a9c4da714a5a7db13a6ccf18b7c302c9a56385b4ad57a25168365b0ad562d568d877e39e7ce431a7cb259429455a63cbcb7061fc18f2f23562852c896bb2)) else (if k < 54 then (if k < 53 then 0xa71df8d44ca452bf8c654c9cfb632975226548a06101756ca3e5d495f8dfffc308308d58a14b22cd2939417913b918ff650820c5f9445a04fbfeb7ff0984b861 else 0x44a251179f50285409450281a116a631b8f7ed383615500f40a168d25d2ed902e9d6a1f68549cee83a5672dd722ba322582c1a32452bf8c7647b2242aec1a392) else (if k < 55 then 0xdabacdb4fc67b0968d262aadc8ad3ee4b544895436df7dd810d74041041374ff67e78897204104137bbc0218d757d1a4ba5db20b12e9d6a162fb5cad7f6981d1 else 0x9d3ab35d5fd198ffe83116ed3ded7525f46f98c05aaf1a489b6caf065b0c7bab0c148886871d5846a4ad634cde3aed5ca545471c9277a2972e92ca05f1c502fb))) else (if k < 60 then (if k < 58 then (if k < 57 then 0x33fffeec92550eec65782eae7395918242473dfef288ba1be9befc5fd7ffd7f1572ac5734ad44974f2f7665c0eb93fca3753ccc7f39ca31c4241dbecdffbc5e2 else 0xce4cccca253e36f39ca851d75a0ba9160a4aad0632bc666f38947b85416c93ad8f5147d5a755ca24aa2f6f2e984df92bc59b7e7cf3de63b4cabd78dbb69da606) else (if k < 59 then 0x9a764b1d729c4eaa38ab4f27558081c9dd42f3abb08eb94ea4b9ce73949192e3c1c68dadfb88df30b056ccf94c05aafd6488610caf94a79a614d3b25389d47d2 else 0x17f5edff5fd891f69a764a713a8fbce728f2754f03c32afdd42f3a9bb93c7d167cea4b9ce73949192e381c68dadfb88df30b056ccf98cb602d57c14d8ad891f6)) else (if k < 62 then (if k < 61 then 0x6ffafe831972d891f69a764a713a8fbce728f2755809a070655ceb93eeea179d5d81bb9347d167e22e95a9d49739ce7292325c8038d1b5bf711be6160ad99f35 else 0xacc045fd7b7fd7f41b123ed34ec9622713ab9ca569e4eaa0084655cebdd42f3a9bb9407d167e227525ce739ca48ced4b91071a36b7ee237cc2c15b33df00bfaf) else (if k < 63 then 0x8205d5bce851f932eb817522c14954e2a01b79ce55703157111813eca3ff5bc6caa7974a2b776fb6a6d9c65d2a6529867bfac0c14ca4443594c0dbce72a923c5 else 0x3ed34ec94e2751f79ce51e4eab03ba85e757607525ce739ca48c971a0e346d6fdc46f98582b667cd6530568be59a218432fedc259a4ed28319eed62a54eb72d4)))))
def tokenBitsB64 (k : Nat) : Nat := (if k < 68 then (if k < 66 then (if k < 65 then 0x5c9adc22750d19f2654cfda058a157a917269b08128ecf19da040ad5a868ca9932a461064f2ea4afc6f9ec35b275292b8deb976a76ea506de739549168be0b12 else 0x9627d7bfc5dd0a5542ac56a7ab1523faa95b59a51b8604854d91b6557e711573e7a67cfa27d4acbd225d2ead94725ba529c892c892e90a904b81f66162855ea4) else (if k < 67 then 0x9d3ae4ad40945225d2eadbcf3c67bd8a657aa46ca7cf1bf6ca85ba812ccb8288bf6a0a9fe2ef6c10255a71fdb028d403eac4bab54f0589f7ae7849870aa4c757 else 0x36fea449f4b22ca875ffcb3e85e606d9c407fe2ce3e449eb1cdb93d6ffdfa89aebf55a85689e4da91c6cde9d630792ae5b6812c9469b18369b721b762193354a)) else (if k < 70 then (if k < 69 then 0x602adc8c5ca2563655cb44c28d3bcc356b222403a638395c2b544c786ead512b13ed2a4eaf6e1a42feb70892efefdf9e3ae03efbd153a0b27d288bda82751c58 else 0xe96eae50aad40d2a721681db70d1850a5d48a156a91eb1e68d9aca540965027d1384c3f18217e28e21bd4ab9fd650a76859409f7fc9858b6b776b156aa5e80c0) else (if k < 71 then 0x2e50ab942ad45d42ad523c69f6261fef178bc53a752a4f2a1aaaa583563c5d28addde858d0 else 0x0)))
def tokenBitsWord (k : Nat) : Nat := (if k < 32 then tokenBitsB0 k else (if k < 64 then tokenBitsB32 k else tokenBitsB64 k))
def tokenBitsAt (j : Nat) := let i:=j/512; let b:=j%512; ((tokenBitsWord i) >>> b) ||| ((tokenBitsWord (i+1)) <<< (512-b))
def decode (j : Nat) : Nat × Nat := let u := tokenBitsAt j; (if u.testBit 0 then (if u.testBit 1 then (0, j+2) else ((u >>> 2) &&& 127, j+9)) else (if u.testBit 1 then (if u.testBit 2 then (if u.testBit 3 then (if u.testBit 4 then (if u.testBit 5 then (if u.testBit 6 then (14, j+7) else (6, j+7)) else (4, j+6)) else (if u.testBit 5 then (10, j+6) else (15, j+6))) else (if u.testBit 4 then (if u.testBit 5 then (7, j+6) else (11, j+6)) else (3, j+5))) else (if u.testBit 3 then (1, j+4) else (if u.testBit 4 then (if u.testBit 5 then (19, j+6) else (17, j+6)) else (9, j+5)))) else (if u.testBit 2 then (if u.testBit 3 then (if u.testBit 4 then (2, j+5) else (if u.testBit 5 then (16, j+6) else (5, j+6))) else (if u.testBit 4 then (8, j+5) else (if u.testBit 5 then (if u.testBit 6 then (18, j+7) else (12, j+7)) else (13, j+6)))) else (240+((u >>> 3) &&& 255), j+11))))
def lengthsB0 (k : Nat) : Nat := (if k < 1 then 0x6c6c6c6c6c6c6c6c6b6b6b6b6b6b6b6b6b6b6b6b6b6b6b6b6b6b6b6b6969676161606060605f575754545453525252515151514f4f4f48382827252221201a1a else (if k < 2 then 0xaeaeaeaeaeaeaaa2a2a29e9a9a9a9a9a9a97979797979797969696968d8d8c84848282827f7f7f7b7a7a7a787878787878787875706f6f6f6f6d6d6d6d6c6c6c else 0xefede6dbdbd5d5d4d4d4d4d4d4d4d4d4ccccccccccc8c3c3c3c3c3c3c3c3c3b9b9b9b9b9b9b9b9b9b9b9b9b9b9b9b9b9b9b9b9b9b9b9b9aeaeaeaeaeaeaeaeae))
def lengthsWord (k : Nat) : Nat := lengthsB0 k
def lengths (i : Nat) := ((lengthsWord (i/64)) >>> ((i%64)*8)) &&& 255
def gapsB0 (k : Nat) : Nat := (if k < 1 then 0x1f81e01400000000000000000000ff0f007003004000000000000007f87e0380180300c020000000003fc3f81f00e01000000000000001fe1fc1f81f03c0f048000000000ff0ff07c03002000000000000007f87f84800000000000000000003fc3fc3b03004000000000000000bf81e01c01800000000000000009d000000000000000000000000077a6604004018020000000000003f43c01c00c01000000000000001fa1e01c01801000000000000000ff4fc06000000000000000000007fa7e04800000000000000000003fd3f0340300c010000000000001ff1fe0fc0780a00000000000000ff8ff0ee0cc09000000000000007fc7f87f07e0f83c120000000003ff3f21c00c01000000000000001ff9fe0fc0780400000000000000ffcff0ee0cc10000000000000007fe7fc380180300c020000000003ff3fe1f80f01c06010000000001ff9ff0fe07c0700800000000000ffcff89c00000000000000000007fe7fc7786708c02000000000003ff3ff1f40c010000000000000003800000000000000000000000001ff0ff0d400000000000000000007e600400401802000000000000000bfc1f80f01c06010000000000005fe1fc1f83e0f058182000000000f006000000000000000000000007804800000000000000000000003c0340300c010000000000000001fe1fe1f83c0f058182000000000ffcff8ff1fc7e2e0c10000000000003e01c01000000000000000000003b03204000000000000000000000fe0780400000000000000000000ef0cc10000000000000000000007f87e0f03c140000000000000001ff0fe0800000000000000000000fa86008000000000000000000007f03f05800000000000000000003fe1f81f030000000000000000007b03004000000000000000000005f81800000000000000000000002ff0ff1fe7e30000000000000001ff9fe3f0f8381000000000000003f13f07818000000000000000001fe9f83c0e060400000000000000ffcff1fc7030200000000000000007f87e0f07060800000000000000000071980800000000000000000000000003f9f1c20000000000000000000007000000000000000000000000001e980000000000000000000000000f0e1880000000000000000000007e58000000000000000000000001f2880000000000000000000000001800000000000000000000000001200000 else (if k < 2 then 0xffe7fe3fe0000000000000000007ff3ff1ff0bf04f00b0030020003ff9ff8ff8780280000000000001ffcffc7fc3fc0fc03c03c024000ffe7fe3fe1fe0fe04a0000000007ff3ff3ff13f00f00b0030020003f99c80800000000000000000000fc03c00c00000000000000000007fe1fa0720600400000000000007ff3ff0ff05f03f04f0090000003f99f80f807804800000000000001fc0fc07c0c81000000000000001fe1fe1c01801000000000000000ff0ff0ef0ca0800000000000003ff9ff8fe0780600000000000001ffcffc7fc3e83c0000000000000ffe7fe3fe1f41e01c018010000019e0040000000000000000000000df00e0040080100000000000001ff9ff1f81e01800000000000000ffcff8ff0cc00000000000000007fe7fc7f87d06801000000000003ff3fe3fc3e83c00000000000001ff9ff1fe1f41e01c0180100000067e01e01e00a00000000000000037f03f01f0250400000000000001ff87f81f8068060020000000000ffc3fc3fc314000000000000000ffc7fc3883102000000000000007fe3fe1fc1e81800000000000003ff3fe1e41800000000000000001ffcffcff0fc06c0280400000000ffe7fe7f87e03602404000000000ff0fc0c00000000000000000003ff9fe0e00000000000000000001ffcffc7fc3fc3f0300000000000ffcfc8c000000000000000000007fe7f47e07406004000000000003ff3fe3fc3fc3f030000000000003f87f09e01200000000000000001f81e01e00e00600800000000000fc0f00f00f00f01e07824000001fe1782780480000000000000000fe09c00800000000000000000007f07e07c03801802000000000003fc3f03c01c00c00800000000001fe1f81e01c01802000000000001ff3ec4c00800803004000000000ff9fe27803000000000000000007fcff13c02400000000000000003fe7f89e01a01806008000000001f14e21c0080000000000000000057807803801802000000000000007e07c0300100200000000000000bb1320200200c010000000000005f89f00c00000000000000000002fc4f809000000000000000000025f00000000000000000000000012f8070060040000000000000000bfc3c03803004000000000000005fe1fc1d819020000000000000005f00f00c00000000000000000005780780600000000000000000003f03c0140000000000000000000 else 0x9308000000000000000000000002210000000000000000000000003cf1c18080000000000000000001f9f87c150020000000000000000fcfc7e0280100000000000000007e7e030040000000000000000003f3f1f8160000000000000000000dc0e078050000000000000000007e1f0fc0f8078070060040000007f3f8f61e41e00c0040000000003f9fc7f0ea0e0060020000000001fcfe3f877073033013003003001fe7f1fc3b83981b00a0000000007f3f8fe1dc1dc0d8040000000003f9fc7f0fe0fe07c038010000001fcfe3f87f07f03f01f00f00f0057f0fc3d819801000000000000007b9e63c400000000000000000003fcff1fe01e01400000000000001fe7f8ff0ff07603401400000000ff3fc7f87f83f01e00e00600400398a004000000000000000000000fe1fc1ec0040000000000000000f30c20e006002000000000000007d87903800000000000000000003fc3f83f81b00800000000000001fe1fc1fc0e40400000000000001ff3fe3f61f20f00600200000000ff9ff1ff0f005000000000000007fcff8ff87a83801800800000003fe7fc7fc3fc1fc0fc0fc0940000fa87807801800000000000000007fc3ec1c40c00400000000000003fe1fe07e01e0160160120000001ff0ff0f00300000000000000000ff87f87f01e00400000000000007fc3fc3fc0fc03c03c0140000007fe7f63e21e00e00600400000003ff3ff1f00f00700300400000001ff9ff8fb0180000000000000000ffcffc7f80f00180100000000007fe7fe3fc1780900000000000003ff3ff1fe0fc0780100200400001ff9ff8ff07e03c0180200000000ffcffc7fc1fc0fc07c0340300107fe7fe3fe17e09e01e00a0000003ff3ff1ff0ff07f0180080000001ff9ff8ff87f83f80d8048018008ffcffc7fc3fc1fc0740240300207fe7fe3fe1fe0fe03e01e01e00c3ff3ff1ff0ff07f01f00f00f0091ff9ff8ff87f83f80f8128200000ffcffc7fc3fc1fc0fc0a40000007fe7fe3fe1fe0fe07e08a0000003ff3ff3f00f003003002000000001fc0e804000000000000000000067e01c0180180180100000000003ff0f50300000000000000000001ff87d0180000000000000000000ffc3ec00c00c00c0040000000007fe1fe07e0000000000000000003ff0ff03f0070030010000000001ff8f80780180180100000000001ffcfc07c03c01c0080000000000))
def gapsWord (k : Nat) : Nat := gapsB0 k
def gaps (i : Nat) := ((gapsWord (i/64)) >>> ((i%64)*109)) &&& 649037107316853453566312041152511
def scoresB0 (k : Nat) : Nat := (if k < 1 then 0x1010100000100000000000000000000000003000000050300000000000000000000000000000203030300030200000101010101 else (if k < 2 then 0x500000000000000000000000000000000000001010000000000000000000a030001000000000300050301000000010100000000000000 else 0x46801e040c0000000000000000000000000000000000030000000000000000000300000000000009030000000000000000000000000000000000001500000000))
def scoresWord (k : Nat) : Nat := scoresB0 k
def scores (i : Nat) := ((scoresWord (i/64)) >>> ((i%64)*8)) &&& 255
def startsB0 (k : Nat) : Nat := (if k < 1 then 0xf600f4e0ec60e9d0e850e500e2f0dea0d4e0d000cb10c900c6f0bec0b6e0b2e0b020aac0a6d0a4f0a2a0a0509f109c00972091d08bc08af0847083207cb07610707068b05f305a90575051b04f804d2049a046a043d041a03f703ea03bd03910363035402fb022601da0175015000b700990086005c0052003c001e00100000 else (if k < 2 then 0x250b24c5248f2466243c237d233b22b32286225920f720d01ef81ec61de71dd31d071cb11bec1b1f1adb1ac71ab31a551a2d19b1191e18e818cb1837182617ea177f173216fa1699166715fb15bc159914711432140413c21391133612db12b71299127b125d122e121d11f111df11cd11bb11aa11831172114b10590fb10f7b else 0x80776c8b690d63e35c0b5a4b58d4589758605752570656e056cc56b8548553db539d52de52b1529d4fb04f6f4f484edc4d914d3a4d1a4b0a4aa847cf47234696453743293fad3f8a3f673e353cb937a9363b3613354c347b33e333bb334732dc32713206319b3127302e2fdb2ec52df62da62b6c2a44279e26b3259b258c254c))
def startsWord (k : Nat) : Nat := startsB0 k
def starts (i : Nat) := ((startsWord (i/64)) >>> ((i%64)*16)) &&& 65535
def sizesB0 (k : Nat) : Nat := (if k < 1 then 0x180205009014080140b0500c028050141605c0a0341301c05018060080b0440e03c020440704c140281707c0e02c0a014060240701c0701c050200801c0305c2b0240f0241f02c05018050180801406 else (if k < 2 then 0x381103c0f0381e028150140a0f40514c08098020980b0901b030020080f0141b0600900c1c014090440b018100180c01c050e00702c10030100400601806018070100600c0300c0201802018230740c else 0x7c374214c85584a0d4090202602004008021941d0202201c021e40b0180e0b40e0146003898090190d8532ac0501435130ed1040409428078040701b06c1b06c1c0d01709c200285f0d0740a42b0080a))
def sizesWord (k : Nat) : Nat := sizesB0 k
def sizes (i : Nat) := ((sizesWord (i/64)) >>> ((i%64)*10)) &&& 1023
def state (i : Nat) := ((1 <<< lengths i)-1) - (gaps i <<< (lengths i - 110))
def cert : SphinxSeed.BitStream.StreamCert := ⟨192,state,scores,starts,sizes,decode⟩
def ok := SphinxSeed.BitStream.fastOK cert rows 240
set_option maxRecDepth 100000 in
theorem Frame_0 : block fok 0 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_32 : block fok 32 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_64 : block fok 64 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_96 : block fok 96 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_128 : block fok 128 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_160 : block fok 160 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_192 : block fok 192 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_224 : block fok 224 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_0 : block geo 0 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_8 : block geo 8 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_16 : block geo 16 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_24 : block geo 24 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_32 : block geo 32 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_40 : block geo 40 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_48 : block geo 48 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_56 : block geo 56 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_64 : block geo 64 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_72 : block geo 72 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_80 : block geo 80 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_88 : block geo 88 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_96 : block geo 96 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_104 : block geo 104 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_112 : block geo 112 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_120 : block geo 120 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_128 : block geo 128 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_136 : block geo 136 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_144 : block geo 144 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_152 : block geo 152 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_160 : block geo 160 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_168 : block geo 168 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_176 : block geo 176 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_184 : block geo 184 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_192 : block geo 192 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_200 : block geo 200 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_208 : block geo 208 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_216 : block geo 216 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_224 : block geo 224 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_232 : block geo 232 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_0 : block ok 0 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_24 : block ok 24 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_48 : block ok 48 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_72 : block ok 72 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_96 : block ok 96 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_120 : block ok 120 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_144 : block ok 144 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_168 : block ok 168 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allFrame : ∀ i < 240, fok i = true := fun i hi => (merge_blocks fok (merge_blocks fok (merge_blocks fok (blocks_all fok 0 32 Frame_0) (blocks_all fok 32 32 Frame_32)) (merge_blocks fok (blocks_all fok 64 32 Frame_64) (blocks_all fok 96 32 Frame_96))) (merge_blocks fok (merge_blocks fok (blocks_all fok 128 32 Frame_128) (blocks_all fok 160 32 Frame_160)) (merge_blocks fok (blocks_all fok 192 32 Frame_192) (blocks_all fok 224 16 Frame_224)))) i (Nat.zero_le _) hi
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allTiles : ∀ i < 240, geo i = true := fun i hi => (merge_blocks geo (merge_blocks geo (merge_blocks geo (merge_blocks geo (blocks_all geo 0 8 Tiles_0) (merge_blocks geo (blocks_all geo 8 8 Tiles_8) (blocks_all geo 16 8 Tiles_16))) (merge_blocks geo (merge_blocks geo (blocks_all geo 24 8 Tiles_24) (blocks_all geo 32 8 Tiles_32)) (merge_blocks geo (blocks_all geo 40 8 Tiles_40) (blocks_all geo 48 8 Tiles_48)))) (merge_blocks geo (merge_blocks geo (merge_blocks geo (blocks_all geo 56 8 Tiles_56) (blocks_all geo 64 8 Tiles_64)) (merge_blocks geo (blocks_all geo 72 8 Tiles_72) (blocks_all geo 80 8 Tiles_80))) (merge_blocks geo (merge_blocks geo (blocks_all geo 88 8 Tiles_88) (blocks_all geo 96 8 Tiles_96)) (merge_blocks geo (blocks_all geo 104 8 Tiles_104) (blocks_all geo 112 8 Tiles_112))))) (merge_blocks geo (merge_blocks geo (merge_blocks geo (blocks_all geo 120 8 Tiles_120) (merge_blocks geo (blocks_all geo 128 8 Tiles_128) (blocks_all geo 136 8 Tiles_136))) (merge_blocks geo (merge_blocks geo (blocks_all geo 144 8 Tiles_144) (blocks_all geo 152 8 Tiles_152)) (merge_blocks geo (blocks_all geo 160 8 Tiles_160) (blocks_all geo 168 8 Tiles_168)))) (merge_blocks geo (merge_blocks geo (merge_blocks geo (blocks_all geo 176 8 Tiles_176) (blocks_all geo 184 8 Tiles_184)) (merge_blocks geo (blocks_all geo 192 8 Tiles_192) (blocks_all geo 200 8 Tiles_200))) (merge_blocks geo (merge_blocks geo (blocks_all geo 208 8 Tiles_208) (blocks_all geo 216 8 Tiles_216)) (merge_blocks geo (blocks_all geo 224 8 Tiles_224) (blocks_all geo 232 8 Tiles_232)))))) i (Nat.zero_le _) hi
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allCovers : ∀ i < 192, ok i = true := fun i hi => (merge_blocks ok (merge_blocks ok (merge_blocks ok (blocks_all ok 0 24 Covers_0) (blocks_all ok 24 24 Covers_24)) (merge_blocks ok (blocks_all ok 48 24 Covers_48) (blocks_all ok 72 24 Covers_72))) (merge_blocks ok (merge_blocks ok (blocks_all ok 96 24 Covers_96) (blocks_all ok 120 24 Covers_120)) (merge_blocks ok (blocks_all ok 144 24 Covers_144) (blocks_all ok 168 24 Covers_168)))) i (Nat.zero_le _) hi
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cover : ScanFrame 4 pts idx := by
  apply frame_by_area (by decide)
  intro i
  have h := allFrame i i.isLt
  simpa [fok,i.isLt] using h
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count : a 4 = 396 := by
  apply (actual_pair cover (toOld (n:=4) (P:=pts) (idx:=idx) (rs:=rows) allTiles) cert (toRun (n:=4) (P:=pts) (idx:=idx) (rs:=rows) allTiles cert allCovers) false false 190 191 (by decide) (by decide) (by decide +kernel) (by decide +kernel)).trans
  decide +kernel
end KnechtHalf4

namespace KnechtHalf5
open SphinxSeed SphinxSeed.BitStream OMA.S_oeis_a366704 KnechtCover
def loB0 (k : Nat) : Nat := (if k < 2 then (if k < 1 then 0x23221b1a191817161523231b1a1413121110151b1b14130e0d0c0b0a14140e0d0908070a0e0e0908050403090905040203050502020002020000000000000000 else 0x4f4e656559584d4c4b4a5044434e59594d4c41403f3e3a3938374d4d414036353433302f2e37414136352c2b2a292726252436362c2b232221201f1e1d242c2c) else (if k < 3 then 0xa6a6988c8b96858483828e8e9a9a81807f7e7b7a797877828e8e8074737e71706f6e6d6c778269686766717065646362616c685c5b6671716564595857565150 else (if k < 4 then 0xe5ecdfdedddcdbd6d5d4d3d2dbcccbcac9c8c7c6c1c0bfbebdbcbbc6b5b4b3b2bdb1b0afaea9a8a7a6b2b1a5a4a3ae9d9c9b9aa6a6a59998979691908f8e9a9a else 0xf9f4f9eeedece7e6)))
def loWord (k : Nat) : Nat := loB0 k
def lo (i : Nat) := ((loWord (i/64)) >>> ((i%64)*8)) &&& 255
def shapeIdxB0 (k : Nat) : Nat := (if k < 2 then (if k < 1 then 0x7ebf1f6ab550e470371b2a550a753294602f170b4582b150a4502713094482311084401f0f074381b0d06430170b054281309044200f07034180b050241007030140803010040000 else 0x97cb98ec691c8a43208fc7a4f2692c9233188bc5ad569b459e3b1c8dc6a1d0db3596c963b144a231087b22c360afd7abb098441d7ebe5eaf20d058240e0501802d166b258905fefe) else (if k < 3 then 0xa8b8dc4e17037f017fbf5f6f94ba55269147a3516f77abcde2ef76bacf6793b9d4928943ba5cee571b85be633097cba73389bcdadd6db65ae4f2692c91a4d296cb2572a94ca26330 else (if k < 4 then 0x4ea71369a4ca612e964aa51269248a411e8e46a31168a44a210e8642a11068240a00fe7e3e9f0f67a3cbe9f2f87bbd8e672389c0df5cadd6ab358783bddced763aeaf56aad52a752 else 0x51a9146a250a813e9e)))
def shapeIdxWord (k : Nat) : Nat := shapeIdxB0 k
def shapeIdx (i : Nat) := ((shapeIdxWord (i/64)) >>> ((i%64)*9)) &&& 511
def rows (i : Nat) := KnechtHalfDictionary.rows (lo i) (shapeIdx i)
def pts : Array Point := #[(49,1),(47,2),(46,4),(46,1),(44,5),(43,7),(44,2),(43,4),(41,8),(40,10),(43,1),(41,5),(40,7),(38,11),(37,13),(41,2),(40,4),(38,8),(37,10),(35,14),(34,16),(40,1),(38,5),(37,7),(35,11),(34,13),(32,17),(31,19),(38,2),(37,4),(35,8),(34,10),(32,14),(31,16),(29,20),(28,22),(37,1),(35,5),(34,7),(32,11),(31,13),(29,17),(28,19),(26,23),(25,25),(35,2),(34,4),(32,8),(31,10),(29,14),(28,16),(26,20),(25,22),(23,26),(22,28),(34,1),(32,5),(31,7),(29,11),(28,13),(26,17),(25,19),(23,23),(22,25),(20,29),(19,31),(32,2),(31,4),(29,8),(28,10),(26,14),(25,16),(23,20),(22,22),(20,26),(19,28),(17,32),(16,34),(31,1),(29,5),(28,7),(26,11),(23,17),(22,19),(20,23),(19,25),(17,29),(16,31),(14,35),(13,37),(29,2),(28,4),(26,8),(25,10),(20,20),(19,22),(17,26),(16,28),(14,32),(13,34),(11,38),(10,40),(28,1),(26,5),(25,7),(23,11),(17,23),(16,25),(14,29),(13,31),(11,35),(10,37),(8,41),(7,43),(26,2),(25,4),(23,8),(22,10),(14,26),(13,28),(11,32),(10,34),(8,38),(7,40),(5,44),(4,46),(25,1),(23,5),(22,7),(20,11),(11,29),(10,31),(8,35),(7,37),(5,41),(4,43),(2,47),(1,49),(23,2),(22,4),(20,8),(19,10),(11,26),(10,28),(8,32),(7,34),(5,38),(4,40),(2,44),(1,46),(22,1),(20,5),(19,7),(17,11),(11,23),(10,25),(8,29),(7,31),(5,35),(4,37),(2,41),(1,43),(20,2),(19,4),(17,8),(16,10),(11,20),(10,22),(8,26),(7,28),(5,32),(4,34),(2,38),(1,40),(19,1),(17,5),(16,7),(14,11),(11,17),(10,19),(8,23),(7,25),(5,29),(4,31),(2,35),(1,37),(17,2),(16,4),(14,8),(13,10),(11,14),(10,16),(8,20),(7,22),(5,26),(4,28),(2,32),(1,34),(16,1),(14,5),(13,7),(11,11),(10,13),(8,17),(7,19),(5,23),(4,25),(2,29),(1,31),(14,2),(13,4),(11,8),(10,10),(8,14),(7,16),(5,20),(4,22),(2,26),(1,28),(13,1),(11,5),(10,7),(8,11),(7,13),(5,17),(4,19),(2,23),(1,25),(11,2),(10,4),(8,8),(7,10),(5,14),(4,16),(2,20),(1,22),(10,1),(8,5),(7,7),(5,11),(4,13),(2,17),(1,19),(8,2),(7,4),(5,8),(4,10),(2,14),(1,16),(7,1),(5,5),(4,7),(2,11),(1,13),(5,2),(4,4),(2,8),(1,10),(4,1),(2,5),(1,7),(2,2),(1,4),(1,1)]
def rankCodeB0 (k : Nat) : Nat := (if k < 5 then (if k < 2 then (if k < 1 then 0x3e21d0c934927d3cab552dd6cc3613399ad86bb85c0e9743c1def67abedf4ff7f40a10894425528a1502b558b95c31588d067b69b2e3713add4f278be1eefd7e406010481c1a0b07 else 0x321bcdc793c20d048f4726d34a7532cd64bf5f32992d469b75b8e5723b21108844221071381ecf48542245209d4e2a550b55a30580cc65b59aadf6f39dccee76bd1e6f984422107d) else (if k < 3 then 0x2615cac61301acd5088442211088442132a5522c15ebb5d31a11088442211088442210592c18cc46d361dced0884422110884422110858af578c863b49a2db844221108844221065 else (if k < 4 then 0x1a8fc7c492414ca50884420d2753a200fe8b4525a11088442211088442211088442210412012c94552a17cbd0884422110840a3518984ba8d44ae84422110884422110884422104d else 0x110a85232188ec7445221409e5b2d19a110884422110884422110884422110884422102c158d0663d1e11c8d0828974b868339cce47e844221108844221108844221108844221036))) else (if k < 7 then (if k < 6 then 0x9864301f0f0984a2e168de110884422110884422110884422110884422110884422101b0d0844028138c05e391c10c844e844221108844221108844221108844221108844221023 else 0x4030161007856110884422110884422110884422110884422110884422110884422100e0684822170b0743824844221108844221108844221108844221108844221108844221014) else (if k < 8 then 0x80e11088442211088442211088442211088442211088442211088442211088442210050201c0c0a844221108844221108844221108844221108844221108844221108844221009 else (if k < 9 then 0x844221108844221108844221108844221108844221108844221108844221108844221000844221108844221108844221108844221108844221108844221108844221108844221002 else 0x21108))))
def rankCodeWord (k : Nat) : Nat := rankCodeB0 k
def rankCode (i : Nat) := ((rankCodeWord (i/64)) >>> ((i%64)*9)) &&& 511
def idx (p : Point) := rankCode (2*((p.1.toNat/3)*17+p.2.toNat/3)+p.1.toNat%3-1)
def fok (i : Nat) : Bool := let p := pts[i]?.getD (0,0); decide (onFrame 5 p) && idx p == i
def geo := geometryCheck 5 pts idx rows
def tokenBitsB0 (k : Nat) : Nat := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x3dd11ed1ce86b17ea86ba4ef2bc8f1beb38a0205f4cbcd8aade554cbc90e5bdf12ca9c9979dd256c549324c6b9a956f05cfaf11e32bcaea885b17ecb065bdf49 else 0x6c87a43a43ac6c7aaea990e6d9f67b9e61401822ba1006ff945b483921e798de310180e67945327f8a001fb758de539453e231a419ce31eeab120ce718f75572) else (if k < 3 then 0xa2a0a70404fa7792617c99eb26cdb06bfb4eabb4eaba768ba638a669a6e5990e2b9a6438ae789f09666b9986323cdb22cb316c400b63f8f6aa2fa8680b17ac55 else 0x31beb8145eae4600ffc4ef24c2f8924540ffc54d71802b8fe14151802bfc3382049f53bc930be688f54202a2a05718053aaa33a93717c4fa0a133de5713e9867)) else (if k < 6 then (if k < 5 then 0xc956340534e554cf72ac875991fc7b642a0500e6358d2948ca1ff882878cdc47b1ddb58600b819f75a9bac41ff8a062a951cf9566ca4da8ffcae5473aea51fca else 0x705343c1e3df0a6868e28a6860e28a695721a0c9b36c1afed3aaed3aae9da2e398d634a52328534e4abb5870038549f5a1e546f19f75a9bac414d392ac700a69) else (if k < 7 then 0x72f255960e0e745b296679495728a7c48329cab1dc778b867936af15b2646bcd2b9453e24194e558ee3bc5c5555553914d14e254242aad2aa8a7c55528c4c451 else 0x50cf89f9b15233dccb25fe4e14cf222179f2af3e5e7c319031c773db76cddb62ddb62d6f52ca727c6f3077192ad0a0a2b94814c7b4ab42028ae500531ed2acb4))) else (if k < 12 then (if k < 10 then (if k < 9 then 0xba9781af7362e03363cb3b36a7bc6c9aeea995e518fe78730aaa916d14f8a2d8fe9074ab2c949b26ec5bcaaaaabc26c6366b516d6b548cf89f9b16ac7b98635d else 0xc77010bc65429b6987b15c5732b95b5ad55caad05b5494ee562a000a29a8e7c514d15c534fb2bd5034c90be2d9ae3f8e6a5b88015d98b736cd766b1a02b03ba2) else (if k < 11 then 0x5638a419064c12aca87148320c94255948e294e419064812aca0714e02a29cc7a07388a7f9201f544a4f8d6423ea895020a3ff2bbea8947716c0c6eb28106618 else 0x33a505e06066a130a81a066da06419ee3b99639d96e190326a340abc1e169a88c29464f918551c10f332160280a71cc6b1a5291943dfc9569184db483270956)) else (if k < 14 then (if k < 13 then 0x1058e28a68ee3b83854532af89464d8e635d1547c58ad088295e55a48ae4e04f8560f6378de2c07bf92ad1e09b693e37848e2c47f1fcf18e940cb25c971bc24b else 0x9563d8430f76b0c8170538cfbad4dd620f7f255a44136d22459162b9a6a20d728ca31ec5352039a8850d0ab40f0a87a1e73a1e47a06419ae3fd96330158b4330) else (if k < 15 then 0x8540ad1262f8bf32a607388735501262f8bf329806718675341262f8bf32763e457551fcd0107145c49317c5f99380aaa58520ad0e63d8de3207bf92ad1f09b6 else 0xc53a5590b3bca31cc6ba48932727d8f670f7c3ec481063dafc9c29aaaf81ffe49f49c73a50fff24fa4e39d2931c673dc9391d4454e02a6e26555580e710e6a6)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 0x661c2aa9552dcb335cd3599538cdf40cffe58e01151206794f1229f1547f483ae5893951ed1fc9725c974c25c97a7c9c29cc679864f92e3784419e894f4ccaf2 else 0xee3128535dd2b55919e9ba9adcbc5698b9796af294642bca31dcd718915869956518e631d6a221dcd0f029de75a1e85ab82bc7724c6faf220e029c4398decd49) else (if k < 19 then 0x12c4733c311a196949e2d4b48a512ec606f1ac671ae8938ee612f4b58fbefb8579463d8ee398ee799804519128d940f63b8e63b9e4cc8308a32229a773ee2658 else 0xabe55a52b322f8bf324ba49986a1a36899ce793bc6399a53dcd85938617d3608ef10579af95694acc8be2fcc92e92661a48500ad71382a8568ab14feb088d5d6)) else (if k < 22 then (if k < 21 then 0xbfd4a2fcb37007797e4590e5fb8815fe5501c550558a7f529a18906418d5d612c4733c311a194bf21c5ba53803bcf2778c7334a7b9a8b270c2fa6a11de20af27 else 0x685358d3b4cd0b38ce743cbb2cc8314c8f15c771cd6d0518f63b8e63b9e34cab28c7318228c895e3b8e657b60a529e1202aacc8ee39a73486804790e2f9c71c2) else (if k < 23 then 0x5290d864d9b60d7f69d5769d574ed171cc6b1a529195122f8ae29a799e64fd29e1d512d230555cc3582be43d91c4738780ee1e095a4f31abe52be43d918c3285 else 0xc3aa25a450aa9ce4a0a426d94e578ae2b9c8a677ca8816d6b5487444445f15c534f33cc9fa53c3aa25a440aaa9e8da2e4e0ac26d95e2b8ae72299df2a305b5ad))) else (if k < 28 then (if k < 26 then (if k < 25 then 0xe67993f4a787544b48609b20d5550d1b7807597e4c0a826d95e2b8ae72299df2a285b5ad52b5874293e9867a8ae3f9ae378cfbad6a12245f15c534f33cc9fa53 else 0xfa9516c53f95804212444ff36c6a57db742c735ec29ea196ef20b753cb77a05b966a7a86a19202809b6578ae2b9c8a677ca860835b5ad5238c6c4548be2b8a69) else (if k < 27 then 0x16c53f9390fc8ae84a5c2f2b1711fc9317c5f9938c84248bf22cb321c88be29f0875a55537ca74c039c410ce7867b116c53f95904212444ff36c6a25a953b125 else 0xa7a86f214f7a0599de5b916ac07f16c531cc571cfe45b14fe56c10849113fcdb1a95f6dd0b1cd2bcdf530d1dc5b4db47b08cdc7239d749564a51916720255483)) else (if k < 30 then (if k < 29 then 0x7cb405fe2d3040771ccaf8114a5b0d3000771ccaf7c14a7b14f028b32cd4c0fe2d8a6398ae39fc8b629fcad021092227f9b6352bedba1639a7796e4595e59966 else 0xecbb42d6736c666011d65d90f12a0639a1ecb9c6578ee7797629bb876077d35420590a39d28737e039d15e29d418580a39d28737d039d15e5f96e438a6478b7f) else (if k < 31 then 0xa31dc25552dc5f3ecaf28c53e2558a6ab45556644cbb55d0b3fcaf20ce34c7b94d654cce341caf3acbb4fceb2bcb72bc8314d5a28ca31dcd7189799c2d828bb2 else 0x140a3329789fb16c9ac6a7a36879a6558a6779464b855c95629b352d1bdefbb8ed9afeb9a6e8796ea9a0e7d9563ff0cf1dd66552735cfb28cdf2bd3337ca32ac)))))
def tokenBitsB32 (k : Nat) : Nat := (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 0xa1dccfa1b6b195e3d8c5d90f791bcca8f03bc701dc9bb14e978f61488714d46f3286b49f49c73a50fe7946f32a893e938e74a1fcf28de653003ca37994ce3ee3 else 0x7f70835939060450ee8ef623588f518cc399520ca3ae2e16c5714c5738b322c8314fee106b26e0c20191946b11ea3198732a92f451a563b8d620e249b8e51bcc) else (if k < 35 then 0x53ab8a3bc938f82d0b6b4a44cef2ece32dc2b5ad6b5052095514cef947b91563db23aaf2d2aa8ef526632c47a8c661ccd8a419af1170b62b8a62b9c59916418a else 0x8a677ca3dc8ab1ed91d579695551b1dea4cc6588f518cc399b153f42cebe2b4de55a554347ceb44ce71821fd805ad6a1ecbb1dcf823f8fe7792e41a8ffcae457)) else (if k < 38 then (if k < 37 then 0xcca3588f518cc399544d0b36ca738caf94053f15a6f2ad2a3043ffc93e938e74a1fed6b50f63ba002014b22ba9d5c51de49c801685b5a5056b5ad6a0a47584aa else 0xc2d8ae298ae71664590629fdc20d64de17c1513128d623d46330e654e341cdb2bc7b99067ca029c83f92e16c5714c5738b322c8314fee106b2480ab40a530638) else (if k < 39 then 0x99e338df29203bdad6a9003fdad6a730d2ee088c37a4f8ce4f99fba9c434bb02230de93e3393e67eea2bca71ddd012c664137ba9620335a2b221bd27c832bf85 else 0x479abc6e1f4d4e8149b27e8831dc779803bc5323e49f32d440a71fe58286859941be405ad6a1be89fa485f14c5314d3b9f7132c77189429a906299cd414b31a4))) else (if k < 44 then (if k < 42 then (if k < 41 then 0x71cc773c879d611464473a50feae02dc871fe2bc2db4c8153fcfb1adc787d7336ca71bce74b78919f750fe598bf350d651947228ec33946b140db29e928b099f else 0xaf2ae4defb9f260bed2831ceb2fc9318c8315dd434ba86d121ec84461bd27c6727ccfdd4ad2814cc73acbf24c632bc699881be5794e3b84c81391dc734a31ec7) else (if k < 43 then 0xb1fc53e37be930aa8b6a43a6d8a6ccc40a729ca3420cc9c946518ee6b8c4bca4f9469ceb807f1fc7b1bc6f18a3922db4842c755145399529cab2bcab1ccaf2ac else 0x4f50839ad494ff2be89f14cf7c8ef5d48073b1a9067d1a314cf1dcea9d04b1a803b9d4418ee3bcc033c778a687c947425204c3a38d9a04f9929d0987471b1605)) else (if k < 46 then (if k < 45 then 0x3e3f2a9cc5789248be2b4aab4a9de7197e4596643d15e3d90e464bb2d03b9e5514cef94c42dad6a90f61215553ccf327e94c8ea568c42aa8fa26779767196f54 else 0xf318e8a78d12b153b41caf20ca31eca334e29a556125cc7dc51dad6a912ed30a28ca71884195e299ef91aca328c841cef2d14e51d1a6142fee929068483d7945) else (if k < 47 then 0x4a678ce379e9af226c947314d3b9f7132c77189429a9de578ee5f917f4a6b119c6b1a6bca33ab612b7172438b725ddf4aa44b832837c681ded6b50df44fd2544 else 0x498be499865d4aca833c9f324e409632a09bdd4987471a787b1fca33a8ab37cb32109222659de5d9d443c4846f32877094579ab749514cd7a10a51c429b501fe)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 0x4408ac886f49f90de423b85767c0df5cb44289e631d14f1c2562a0e3d8ee3fc4319e7f07796f225846833a2fc7022cc32ea32d031ce1834c3082121ec846833a else 0x3f71de8f91e5c77a3e5190af4dc838ac23c5b665bcb12147b39cb31fc8723e4956559b8554ab1df9f2afb6e858e74a2dc831fce3ca33eea1bcf5e6780d795678) else (if k < 51 then 0xae28ef24e410b42dad282b5ad6b5052095514cef947b91563dabc2955477a55e14be25629941bd841e51bcca1ded6b50df44fd24579563f8a7460531ec254632 else 0xf4af1fc53912c6840cd2866b8fe9b9c72c13743cdb328378de93e938e74a1fcf28de650ef6b5a86fa27e922cf8ad37956951821fd845ad6a1ec774107a115d4e)) else (if k < 54 then (if k < 53 then 0x75ad6a995cc3883be999ad7be6700ce4f99fbaa70486f24f81fc6faea315d65e18f70af29c9f3af0b6418fe62a4590e53ab49e6357ca8d9de438aff489611186 else 0x829ad13e51d24a4b927b89fb5ad5225d2ce86727c9f9486f55fd233ecc724c73a21e4c04a2bcd5222c87f9888721d27e8f10eb42fee952c515c6b1ae9c0d635d) else (if k < 55 then 0x9fa4a89e631d14f182562a26839c6579ae55cc6b9463d94669c530b65c2dd38b5ad42d9c655d0f743da0e559c6579748771dcea35c5b4bb31f749a0ee3ba4fd5 else 0x2837c88b5ad437d13f49513cc63a29e3c4ac529e69277977443c88bc128af356e92d4028c7b9a554124e8a749326c77bd4d601dcaf9606506f8c03bdad6a1be8))) else (if k < 60 then (if k < 58 then (if k < 57 then 0xd287fb5ad43d8ee7e08422ba9d5c51de49c7e1685b5a5056b5ad6a0a47184aa8a677ca3dc8ab1ed91d57969555131dea4cc6588f518cc3992cec54dd1338caf3 else 0xad409b06793e649bc0be418ae737be66c137ba930e8e347b3c75504899ae698c110643b4651a9882f996358266a4a89a8673a6fc569bcab4a8c10fff24fa4e39) else (if k < 59 then 0x459865d50e1a61c0b6fc1f417e5b91e2d8b62d90e2995f21ec846833a498be499865d50a08f2cc8716f8d30a200487b211e5990e2df08d06749317c9330cbaa8 else 0x4db47b1bcc895564a519d05548316c53f93a0fc8ae84a5e2f2b17129c7324c5f17e64842488a638ce7b926352aa9be53a367596e438a629f244b08d06745f920)) else (if k < 62 then (if k < 61 then 0x53e0fe79467dd4378cd253cb042ca729e5c1b65394e3d9941be800df44fd2544f318e8a79212b168028ee678ee678ee3dc4319e14dfc16e298a66fa618e7c45b else 0xa0aecc859be5b95e539df57589e67993f4a57450e660374c12ab4aba2a4a899fe7195f4538ee4f8de44cfa50c7faa02b9cae39f2c1b66afa1639d288f20c5f38) else (if k < 63 then 0xab0438c77453e2785bdc8a7c4c9825551ce54c95695a2bc8f17ce1ec88ca3e580771ce87954533be5301796d6b548e32cd2f else 0x0)))))
def tokenBitsWord (k : Nat) : Nat := (if k < 32 then tokenBitsB0 k else tokenBitsB32 k)
def tokenBitsAt (j : Nat) := let i:=j/512; let b:=j%512; ((tokenBitsWord i) >>> b) ||| ((tokenBitsWord (i+1)) <<< (512-b))
def decode (j : Nat) : Nat × Nat := let u := tokenBitsAt j; (if u.testBit 0 then (if u.testBit 1 then ((u >>> 2) &&& 255, j+10) else (0, j+2)) else (if u.testBit 1 then (if u.testBit 2 then (if u.testBit 3 then (if u.testBit 4 then (if u.testBit 5 then (8, j+6) else (if u.testBit 6 then (7, j+7) else (18, j+7))) else (if u.testBit 5 then (if u.testBit 6 then (13, j+7) else (if u.testBit 7 then (6, j+8) else (12, j+8))) else (10, j+6))) else (if u.testBit 4 then (2, j+5) else (if u.testBit 5 then (11, j+6) else (16, j+6)))) else (if u.testBit 3 then (1, j+4) else (if u.testBit 4 then (3, j+5) else (if u.testBit 5 then (19, j+6) else (17, j+6))))) else (if u.testBit 2 then (if u.testBit 3 then (if u.testBit 4 then (9, j+5) else (if u.testBit 5 then (5, j+6) else (14, j+6))) else (if u.testBit 4 then (15, j+5) else (4, j+5))) else (264+((u >>> 3) &&& 255), j+11))))
def lengthsB0 (k : Nat) : Nat := (if k < 1 then 0x4221104813f1ecf67a3d1e0f0783c1e0ee773b9dcee773b9dcee77369b4da6d361b0d86c361b0d66b359acd66b359acd66b351a8d46a3499cae572b950a8542a14ca44f279204a21 else (if k < 2 then 0x633198cc6633198cc65d2e974ba5d2e974ba5d2e974ba5d2e974ba592c964af57abd5cae572b95ca55128944a24f269349a4d269349a4ba5d2e974ba5d2e9248a412090482310884 else 0x40e050279bcde6f3763b1d8dc6db6db6db6db6db6db6db6db6db6db6db6db68b45a2d168b45a2d168b4594c9633198cc6633198cc6))
def lengthsWord (k : Nat) : Nat := lengthsB0 k
def lengths (i : Nat) := ((lengthsWord (i/64)) >>> ((i%64)*9)) &&& 511
def gapsB0 (k : Nat) : Nat := (if k < 1 then 0xff9fe2680600400000000000001ff3fc4e00e00e00c010000000037f87e0000000000000000000005fe1fe1fe1f818000000000000001e00a0000000000000000000005f88f0060040000000000000000bf13a0380380300400000000000fc0900000000000000000000001f81a01a00a0000000000000000fc0700300100000000000000001f81a01a01a01802000000000003fc1700000000000000000000007f87e0780380180100000000000ff0fc0f00e00c01000000000003f43c03c02400000000000000007f86e0660640600800000000000ff4fc0f00a00801000000000001fe9f81e01e01e02400000000003fe3fc3f82700200000000000007fc7f87f0760740a00000000000ffc5f80e00c0080000000000001ff95f01c0180100000000000003ff3fe3f81f00e00800000000007fe7fc7f076064080000000000097c038030020000000000000001578070060040000000000000002ff0fe07c0380200000000000005fe1fc1d81902000000000000002f8078060000000000000000000af00f00c0000000000000000001a01801000000000000000000003c03c02802004000000000000007f87f83e0180100000000000000ff0ff0ec0c01000000000000001ff9fe0f80780600000000000003ff3fc1f80f00800000000000007fe7f8760660880000000000000ffcff0ee0cc1000000000000001ff9ff0fe0600400000000000003ff3fe1fc0f80e01000000000007fe7fc6f86f0dc3210000000000ffcff8ef0c01000000000000001ff9ff1de19c2300800000000003ff3fe3fc3f87e1f050000000002ff8700600400000000000000006ff0ff0fc0f01c0602000000000ffe7f8380000000000000000001ffcff87f03f07c18000000000017f8700600400000000000000000ffcff8ff0ff1f8600000000000000000f80700400000000000000000003b03204000000000000000000007e07c0f03c140000000000000007f03c02000000000000000000013e01c0300800000000000000003bc3304000000000000000000007f87e0f03c140000000000000007fc3f8200000000000000000000ff87e07c0c000000000000000003c33846010000000000000000007e2700c0200000000000000000000f01200000000000000000000000000000007a60000000000000000000000000fcb00000 else (if k < 2 then 0xffe7fe3fe07e01e012000000001ffcffc7fc1f80f0060000000003ff9ff8ff83f81f80f8078028007ff3ff1ff0f0050000000000000ffe7fe3fe1fc0b8010000000001ffcffc7fc3fc16c024030020003ff9ff8ff87f82f8048040040007ff3ff1ff0ff05f00f00f0050000ee0660220000000000000000001fc0fc07c03c028000000000001f80780180000000000000000003f50f00f00300000000000000007ee1e6062000000000000000000ffc3f43c40c0000000000000001ff87f81f8078050000000000003ff0ff03f00f00f00f0070030017fe1fe1e0060000000000000000ffc3fc3f80f0020000000000003f81f80f80000000000000000007f03f01f00f0050000000000000fee7e63e20e0060080000000001ffcffc5d40c0040000000000003ff9ff8ff05e0240000000000007ff3ff1ff0bf04f00f00500000007e01e01e0060000000000000003fc1fc0fc0740c0100000000003ff9ff8ff87f87e0600000000007fe7bb79a788780600000000000ffcff8ff0ff0fc0c00000000001ff9ff1ff1ff1e01800000000001ff87f8078030000000000000003ff0ff00f0090000000000000007fe1fe0fe06c080000000000001ffcffc7fc358400000000000003ff9ff8ff87d8918008000000007fe3fe1fe1e01800000000000007e01e0060000000000000000000fdc3cc0c4000000000000000001ff07e01c0000000000000000003ff0ff03f00f005000000000000ffe7fe3fe1f81200000000000003fc3fc000000000000000000003fd9fe0fc0780700600400000007ff3f31c0000000000000000000ffe7fe200000000000000000001ffcffc780300200000000000003ff9ff8fe0780600000000000007ff3ff1ff0cc000000000000000f3cf08f00c00000000000000001f79f91f01e01c01801000000003ff3ce3000000000000000000007fe7fc000000000000000000000ffcff8e00c00800000000000001ff9ff1f81e01800000000000003ff3fe3fc3300000000000000003ff0ff0fc050000000000000000fff3fe3fc178030020000000001ffcffcfd0500000000000000003ff9ff9fa1400000000000000007ff3ff3f4380380180000000000ffe7fe7f87e07e0740600800001e39c0c808000000000000000002de6188000000000000000000007fcff11c00c0080000000000000 else 0x40000000000000000000000000000000000000000000000000000738e1c1c0c020000000000000007c3c3c060000000000000000000f8787c0f00e01e00a0000000003f3f1f0780e00c00400000000007e7e3f0fc1f81f80a80000000007e1f00c00800000000000000001fcfc3a060040000000000000003f9fc7f0fe0fe060020000000001f81e03c00c00000000000000001f81e00c00600400000000000003f03e01e01e01a01201801000007e1f80300200000000000000001fc3f83d80080000000000000003f87f07f0070050010000000000ff0f60660020020020000000001fe1fc3fc0d40000000000000007fcfd0f80000000000000000000ff9ff1fb0f90780300100000001ff3fe3fe1ea0000000000000003fe7fc7fc3d41c00c00400000007fcff8ff87b83b81b0080000000ff9ff1ff0ff03f00a0080080001ff3fe3fe1fe07e01e01e0120003fe7fc7fc3fc1f40c40400000007fcff8ff87f83f81f00e00400007e43c0000000000000000000000ff87d8388180080000000000001ff0ff00d00c0080000000000003fe1fe01e01a0120180100000007fc3fc1f40f0060000000000000ff87f83f81e80c8060040000001ff0ff07f03f01a0080080000003fe1fe0fe07e03e01e0120000007fc3fc3c00c0000000000000001ff9ff8f807803801800800000037f87b8198008000000000000007fe60e2062022000000000000007fe1ea060000000000000000000ffc3fc0f4004000000000000001ff87f81f8000000000000000003ff1ff0ff03e01c0080000000007fe3fe1fe07e03e01e01e00a001ffcffc7f4004000000000000003ff9ff8fe8788280000000000007ff3ff1ff000000000000000000))
def gapsWord (k : Nat) : Nat := gapsB0 k
def gaps (i : Nat) := ((gapsWord (i/64)) >>> ((i%64)*107)) &&& 162259276829213363391578010288127
def scoresB0 (k : Nat) : Nat := (if k < 1 then 0xc01400010400c00000000800410800000000000000000c00000000000000000000000000000000000400000000c0001 else (if k < 2 then 0xc0000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000140 else 0x1fa48200000180000000000000000000000000000000000000000000000000000000000))
def scoresWord (k : Nat) : Nat := scoresB0 k
def scores (i : Nat) := ((scoresWord (i/64)) >>> ((i%64)*6)) &&& 63
def startsB0 (k : Nat) : Nat := (if k < 1 then 0x290c510093e922723ee47508de113a1f1e3dcc7a58ea21cb838586f98dc81a6232906268c1617dc2f0c5d18b83157c28904fd89d2124e224c41807ea0f641da839e87170d6c1a4033d86280bfa17a02d1853f096c11d0220842f07f20df41ac833005ec0aec138823c041607680d5017a00b6011000c0000 else (if k < 2 then 0x6998d0519b332f562c2bf15740acce5934b069549a9ec5300a29d3b8a67f4b7a964d27da4a048628f711caa35f46228b8d141a25942f07c6cf831ecd3d3c79d0f2e1e2e3b8275a4e889c9438fe7154da09adc358e68dccb5192731e66198c0417f32ebe5c94b6f96b12c44578cad2155b2a4c5414a6c14a5 else 0x1b9dee3f5a2fae415ba6b2c5611a11741067f8cf459e4d3aca6ee4db49b19326a6314c1e95e12b6e4c0496b8e3d11d61b6427183e506120b7c15a81ed026a021c0197fc4ee4dd97bb07740ae661ca439397254e055bd2b6c2))
def startsWord (k : Nat) : Nat := startsB0 k
def starts (i : Nat) := ((startsWord (i/64)) >>> ((i%64)*15)) &&& 32767
def sizesB0 (k : Nat) : Nat := (if k < 1 then 0x180d1480d01c050100e1580602c120280a014060681b06c1101806018060641c01806068180540c0200b01806044060081101c020280a04808014050300e01406020090400701c08020061040601806 else (if k < 2 then 0x1641e0740b0f4450d443018170b81b02c240d02d0900704c0b0340f03c0f0280503c050985e0080801c050180c0400b02c14018070a00a008150840d01813028020500a03008054090240a0200601808 else 0x265aec542480804c0a3100a02c1900c1008006018230200c0b0020d0021d47e09c260500e008020380e0380702095028050841002c020082302c1e))
def sizesWord (k : Nat) : Nat := sizesB0 k
def sizes (i : Nat) := ((sizesWord (i/64)) >>> ((i%64)*10)) &&& 1023
def state (i : Nat) := ((1 <<< lengths i)-1) - (gaps i <<< (lengths i - 108))
def cert : SphinxSeed.BitStream.StreamCert := ⟨175,state,scores,starts,sizes,decode⟩
def ok := SphinxSeed.BitStream.fastOK cert rows 264
set_option maxRecDepth 100000 in
theorem Frame_0 : block fok 0 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_32 : block fok 32 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_64 : block fok 64 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_96 : block fok 96 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_128 : block fok 128 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_160 : block fok 160 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_192 : block fok 192 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_224 : block fok 224 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Frame_256 : block fok 256 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_0 : block geo 0 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_8 : block geo 8 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_16 : block geo 16 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_24 : block geo 24 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_32 : block geo 32 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_40 : block geo 40 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_48 : block geo 48 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_56 : block geo 56 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_64 : block geo 64 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_72 : block geo 72 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_80 : block geo 80 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_88 : block geo 88 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_96 : block geo 96 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_104 : block geo 104 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_112 : block geo 112 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_120 : block geo 120 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_128 : block geo 128 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_136 : block geo 136 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_144 : block geo 144 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_152 : block geo 152 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_160 : block geo 160 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_168 : block geo 168 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_176 : block geo 176 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_184 : block geo 184 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_192 : block geo 192 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_200 : block geo 200 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_208 : block geo 208 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_216 : block geo 216 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_224 : block geo 224 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_232 : block geo 232 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_240 : block geo 240 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_248 : block geo 248 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Tiles_256 : block geo 256 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_0 : block ok 0 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_24 : block ok 24 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_48 : block ok 48 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_72 : block ok 72 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_96 : block ok 96 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_120 : block ok 120 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_144 : block ok 144 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Covers_168 : block ok 168 7 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allFrame : ∀ i < 264, fok i = true := fun i hi => (merge_blocks fok (merge_blocks fok (merge_blocks fok (blocks_all fok 0 32 Frame_0) (blocks_all fok 32 32 Frame_32)) (merge_blocks fok (blocks_all fok 64 32 Frame_64) (blocks_all fok 96 32 Frame_96))) (merge_blocks fok (merge_blocks fok (blocks_all fok 128 32 Frame_128) (blocks_all fok 160 32 Frame_160)) (merge_blocks fok (blocks_all fok 192 32 Frame_192) (merge_blocks fok (blocks_all fok 224 32 Frame_224) (blocks_all fok 256 8 Frame_256))))) i (Nat.zero_le _) hi
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allTiles : ∀ i < 264, geo i = true := fun i hi => (merge_blocks geo (merge_blocks geo (merge_blocks geo (merge_blocks geo (merge_blocks geo (blocks_all geo 0 8 Tiles_0) (blocks_all geo 8 8 Tiles_8)) (merge_blocks geo (blocks_all geo 16 8 Tiles_16) (blocks_all geo 24 8 Tiles_24))) (merge_blocks geo (merge_blocks geo (blocks_all geo 32 8 Tiles_32) (blocks_all geo 40 8 Tiles_40)) (merge_blocks geo (blocks_all geo 48 8 Tiles_48) (blocks_all geo 56 8 Tiles_56)))) (merge_blocks geo (merge_blocks geo (merge_blocks geo (blocks_all geo 64 8 Tiles_64) (blocks_all geo 72 8 Tiles_72)) (merge_blocks geo (blocks_all geo 80 8 Tiles_80) (blocks_all geo 88 8 Tiles_88))) (merge_blocks geo (merge_blocks geo (blocks_all geo 96 8 Tiles_96) (blocks_all geo 104 8 Tiles_104)) (merge_blocks geo (blocks_all geo 112 8 Tiles_112) (blocks_all geo 120 8 Tiles_120))))) (merge_blocks geo (merge_blocks geo (merge_blocks geo (merge_blocks geo (blocks_all geo 128 8 Tiles_128) (blocks_all geo 136 8 Tiles_136)) (merge_blocks geo (blocks_all geo 144 8 Tiles_144) (blocks_all geo 152 8 Tiles_152))) (merge_blocks geo (merge_blocks geo (blocks_all geo 160 8 Tiles_160) (blocks_all geo 168 8 Tiles_168)) (merge_blocks geo (blocks_all geo 176 8 Tiles_176) (blocks_all geo 184 8 Tiles_184)))) (merge_blocks geo (merge_blocks geo (merge_blocks geo (blocks_all geo 192 8 Tiles_192) (blocks_all geo 200 8 Tiles_200)) (merge_blocks geo (blocks_all geo 208 8 Tiles_208) (blocks_all geo 216 8 Tiles_216))) (merge_blocks geo (merge_blocks geo (blocks_all geo 224 8 Tiles_224) (blocks_all geo 232 8 Tiles_232)) (merge_blocks geo (blocks_all geo 240 8 Tiles_240) (merge_blocks geo (blocks_all geo 248 8 Tiles_248) (blocks_all geo 256 8 Tiles_256))))))) i (Nat.zero_le _) hi
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allCovers : ∀ i < 175, ok i = true := fun i hi => (merge_blocks ok (merge_blocks ok (merge_blocks ok (blocks_all ok 0 24 Covers_0) (blocks_all ok 24 24 Covers_24)) (merge_blocks ok (blocks_all ok 48 24 Covers_48) (blocks_all ok 72 24 Covers_72))) (merge_blocks ok (merge_blocks ok (blocks_all ok 96 24 Covers_96) (blocks_all ok 120 24 Covers_120)) (merge_blocks ok (blocks_all ok 144 24 Covers_144) (blocks_all ok 168 7 Covers_168)))) i (Nat.zero_le _) hi
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cover : ScanFrame 5 pts idx := by
  apply frame_by_area (by decide)
  intro i
  have h := allFrame i i.isLt
  simpa [fok,i.isLt] using h
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count : a 5 = 144 := by
  apply (actual_pair cover (toOld (n:=5) (P:=pts) (idx:=idx) (rs:=rows) allTiles) cert (toRun (n:=5) (P:=pts) (idx:=idx) (rs:=rows) allTiles cert allCovers) true true 173 174 (by decide) (by decide) (by decide +kernel) (by decide +kernel)).trans
  decide +kernel
end KnechtHalf5


namespace KnechtSphinx

abbrev State := Fin 343
def transitions : Array (List State) := #[
  [163, 173, 217, 225, 246, 252, 295, 306, 342],
  [],
  [],
  [],
  [],
  [338, 340],
  [175, 227, 254, 308, 337],
  [],
  [170, 222, 249, 303, 330],
  [],
  [],
  [175, 227, 254, 308],
  [],
  [],
  [],
  [],
  [172, 224, 251, 305],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [24, 44, 45, 90, 91, 109, 110, 181, 183, 184, 190, 191],
  [],
  [],
  [],
  [144],
  [],
  [135],
  [1, 2],
  [],
  [],
  [],
  [],
  [51],
  [],
  [],
  [],
  [120],
  [],
  [49],
  [],
  [51],
  [],
  [],
  [0],
  [46, 148, 155, 199, 206, 231, 238, 272, 279],
  [],
  [339, 341],
  [],
  [],
  [],
  [],
  [173, 225, 252, 306],
  [],
  [],
  [],
  [],
  [],
  [72, 95, 123, 188, 212, 219],
  [],
  [167, 179],
  [51, 74],
  [],
  [],
  [78],
  [24, 97, 107],
  [],
  [],
  [1],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [333],
  [],
  [],
  [],
  [138],
  [],
  [],
  [],
  [6],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [335],
  [],
  [],
  [],
  [140],
  [],
  [],
  [],
  [8],
  [],
  [],
  [],
  [],
  [],
  [],
  [268, 329],
  [],
  [],
  [163, 217, 246, 295],
  [],
  [154, 205, 237, 278],
  [],
  [],
  [],
  [258, 264, 319, 325],
  [12, 13],
  [],
  [],
  [],
  [],
  [56],
  [],
  [],
  [],
  [],
  [],
  [56],
  [],
  [11],
  [56],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [156, 207, 239, 280],
  [],
  [],
  [56],
  [],
  [],
  [],
  [],
  [14],
  [],
  [],
  [],
  [],
  [],
  [158, 209, 241, 282],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [286, 287],
  [],
  [],
  [],
  [],
  [300],
  [],
  [],
  [],
  [],
  [],
  [300],
  [],
  [285],
  [],
  [],
  [],
  [300],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [300],
  [],
  [],
  [],
  [],
  [288],
  [26, 27],
  [],
  [],
  [],
  [],
  [64],
  [],
  [],
  [],
  [124],
  [],
  [64],
  [],
  [25],
  [64, 80],
  [],
  [],
  [82],
  [48, 101, 113],
  [],
  [],
  [64],
  [],
  [],
  [],
  [],
  [28],
  [],
  [],
  [],
  [29],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [31],
  [117, 118],
  [],
  [],
  [],
  [],
  [128],
  [],
  [],
  [],
  [],
  [],
  [128],
  [],
  [116],
  [125],
  [],
  [65],
  [],
  [67],
  [],
  [],
  [32],
  [128],
  [],
  [],
  [],
  [],
  [86],
  [103, 115],
  [],
  [],
  [33],
  [],
  [],
  [128],
  [],
  [],
  [],
  [],
  [119],
  [],
  [],
  [],
  [],
  [],
  [],
  [37],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [128],
  [],
  [],
  [69],
  [],
  [41],
  [],
  [105, 119],
  [],
  [45],
  [],
  [],
  [48]]

def neighbors (s : State) : List State := transitions[s.val]?.getD []

def paths : ℕ → State → Multiset State
  | 0,s => {s}
  | n+1,s => (↑(neighbors s) : Multiset State).bind (paths n)

def advance (v : State → ℤ) (s : State) : ℤ := ((↑(neighbors s) : Multiset State).map v).sum

def walk (n : ℕ) (s t : State) : ℤ := (advance^[n]) (fun u => if u=t then 1 else 0) s


def Short (f : ℕ → ℤ) : Prop :=
  ∀ k, f k + 8 * f (k+2) + f (k+4) = 5 * f (k+1) + 5 * f (k+3)

end KnechtSphinx

namespace KnechtSphinx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bags : ∀ s : State, paths 6 s + 8 • paths 12 s + paths 18 s = 5 • paths 9 s + 5 • paths 15 s := by decide +kernel

private theorem eval_paths (n : ℕ) (v : State → ℤ) (s : State) : ((paths n s).map v).sum = (advance^[n]) v s := by
  induction n generalizing s with
  | zero => simp [paths]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp [paths, advance, Multiset.map_bind, Multiset.sum_bind, ih]

private theorem seed (v : State → ℤ) (s : State) :
    (advance^[6]) v s + 8 * (advance^[12]) v s + (advance^[18]) v s = 5 * (advance^[9]) v s + 5 * (advance^[15]) v s := by
  have h := congrArg (fun m : Multiset State => (m.map v).sum) (bags s)
  change _ = _ at h
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.sum_add, Multiset.sum_nsmul, eval_paths, nsmul_eq_mul, Nat.cast_ofNat] at h
  exact h

theorem walk_short (s t : State) (b : ℕ) (hb : 6 ≤ b) : Short (fun j => walk (b + 3*j) s t) := by
  intro k
  let v : State → ℤ := fun u => if u = t then 1 else 0
  have h := seed ((advance^[b+3*k-6]) v) s
  simp only [← Function.iterate_add_apply] at h
  rw [show 6+(b+3*k-6) = b+3*k by omega,
      show 9+(b+3*k-6) = b+3*(k+1) by omega,
      show 12+(b+3*k-6) = b+3*(k+2) by omega,
      show 15+(b+3*k-6) = b+3*(k+3) by omega,
      show 18+(b+3*k-6) = b+3*(k+4) by omega] at h
  exact h

end KnechtSphinx

namespace KnechtSphinx
open OMA.S_oeis_a366704
def masks : Array ℕ := #[
  0, 1, 4, 5, 6, 7, 12, 14, 15, 16, 17, 24, 25,
  28, 29, 30, 31, 48, 49, 56, 57, 60, 61, 62, 63, 192,
  193, 196, 197, 204, 206, 207, 224, 225, 228, 229, 230, 231, 236,
  238, 239, 240, 241, 248, 249, 252, 253, 254, 255, 259, 262, 263,
  275, 279, 283, 286, 287, 307, 311, 315, 318, 319, 451, 454, 455,
  483, 486, 487, 499, 503, 507, 510, 511, 1036, 1037, 1048, 1049, 1052,
  1053, 1228, 1229, 1244, 1245, 1260, 1261, 1276, 1277, 1307, 1311, 1592, 1593,
  1596, 1597, 1851, 1854, 1855, 3086, 3087, 3102, 3103, 3278, 3279, 3310, 3311,
  3326, 3327, 3596, 3597, 3608, 3609, 3612, 3613, 3788, 3789, 3820, 3821, 3832,
  3833, 3836, 3837, 3855, 3867, 3870, 3871, 4047, 4079, 4091, 4094, 4095, 4144,
  4145, 4148, 4156, 4158, 4159, 4208, 4209, 4212, 4220, 4222, 4223, 4403, 4407,
  4467, 4471, 6368, 6369, 6372, 6373, 6374, 6375, 6380, 6382, 6383, 6384, 6385,
  6396, 6398, 6399, 6627, 6630, 6631, 6643, 6647, 7230, 7231, 7294, 7295, 7404,
  7405, 7416, 7417, 7420, 7421, 7675, 7679, 7740, 7741, 7804, 7805, 7999, 8063,
  12344, 12345, 12348, 12349, 12603, 12606, 12607, 14384, 14385, 14388, 14389, 14396, 14398,
  14399, 14432, 14433, 14436, 14437, 14438, 14439, 14444, 14446, 14447, 14448, 14449, 14460,
  14462, 14463, 14643, 14646, 14647, 14691, 14694, 14695, 14707, 14711, 15420, 15421, 15468,
  15469, 15480, 15481, 15484, 15485, 15739, 15743, 49376, 49377, 49380, 49381, 49382, 49383,
  49388, 49390, 49391, 49392, 49393, 49404, 49406, 49407, 49635, 49638, 49639, 49651, 49655,
  50412, 50413, 50424, 50425, 50428, 50429, 50683, 50687, 52462, 52463, 52478, 52479, 52972,
  52973, 52984, 52985, 52988, 52989, 53231, 53243, 53246, 53247, 57536, 57537, 57540, 57541,
  57542, 57543, 57548, 57550, 57551, 57552, 57553, 57564, 57566, 57567, 57584, 57585, 57592,
  57593, 57596, 57597, 57598, 57599, 57795, 57798, 57799, 57811, 57815, 57843, 57847, 57851,
  57854, 57855, 58572, 58573, 58584, 58585, 58588, 58589, 58843, 58847, 59128, 59129, 59132,
  59133, 59387, 59390, 59391, 60622, 60623, 60638, 60639, 61132, 61133, 61144, 61145, 61148,
  61149, 61391, 61403, 61406, 61407, 61680, 61681, 61684, 61692, 61694, 61695, 61939, 61943,
  64766, 64767, 65276, 65277, 65535]
def mask (s : State) : ℕ := masks[s.val]?.getD 0

/-- Encode planar triple-centroid coordinates by four rows, two parities per row. -/
def tileBits (p : Finset Point) : ℕ :=
  ∑ c ∈ p, 2^(8*(c.1.toNat/3)+2*(c.2.toNat/3)+(c.1.toNat%3-1))

/-- Physical placements in rows 0..3 that first meet column 0, generated from the actual sphinx. -/
def physicalTiles : Finset ℕ :=
  let anchors := (Finset.range 9).product (Finset.range 12)
  anchors.biUnion (fun p => ((copiesAt ((p.1 : ℤ), (p.2 : ℤ))).filter (fun t =>
    (∀ c ∈ t, 0 ≤ c.1 ∧ c.1 < 9 ∧ 0 ≤ c.2 ∧ c.2 < 12) ∧ ∃ c ∈ t, c.1 < 3)).image tileBits)

def compactTiles : List ℕ := [287, 1055, 1148, 4220, 15880, 15904, 63520, 63616, 66311, 67100, 67331, 67352, 265244, 268400, 269324, 269408, 407584, 790024, 920584, 923680, 1060976, 1077296, 1630336, 3160096, 3682336, 3694720, 12640384, 14729344]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem physical_tiles_checked : physicalTiles = compactTiles.toFinset := by decide +kernel

/-- Fill the first available bit of the leftmost strip column. -/
def fill (tiles : Finset ℕ) : ℕ → ℕ → Multiset ℕ
  | 0,s => if s%256=255 then {s/256} else 0
  | n+1,s =>
    if s%256=255 then {s/256} else
    let i := ((List.range 8).find? (fun i => !s.testBit i)).getD 8
    (tiles.val.filter (fun t => t.testBit i ∧ (s &&& t) = 0)).bind
      (fun t => fill tiles n (s ||| t))

def physicalAdvance (v : ℕ → ℤ) (s : ℕ) : ℤ :=
  ((fill physicalTiles 8 s).map v).sum

def physicalWalk (n s t : ℕ) : ℤ :=
  (physicalAdvance^[n]) (fun u => if u = t then 1 else 0) s

set_option maxRecDepth 12000 in
private theorem transition_checked : ∀ s : State,
    fill compactTiles.toFinset 8 (mask s) = ((↑(neighbors s):Multiset State).map mask) := by decide +kernel

private def locate : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,lo,_,_ => lo
  | n+1,lo,hi,x =>
    let mid := (lo+hi)/2
    if masks[mid]?.getD 0 < x then locate n (mid+1) hi x else locate n lo mid x

private theorem mask_inverse : ∀ s : State, locate 9 0 343 (mask s) = s.val := by decide +kernel

private theorem masks_injective : Function.Injective mask := by
  intro s t h
  exact Fin.ext ((mask_inverse s).symm.trans ((congrArg (locate 9 0 343) h).trans (mask_inverse t)))

private theorem intertwines (v : ℕ → ℤ) (s : State) :
    physicalAdvance v (mask s) = advance (v ∘ mask) s := by
  simp only [physicalAdvance, physical_tiles_checked, transition_checked, Multiset.map_map, advance]

theorem physical_agrees (n : ℕ) (s t : State) : physicalWalk n (mask s) (mask t) = walk n s t := by
  let v : ℕ → ℤ := fun u => if u=mask t then 1 else 0
  have iter (k : ℕ) : ((physicalAdvance^[k]) v) ∘ mask = (advance^[k]) (v ∘ mask) := by
    induction k with
    | zero => simp only [Function.iterate_zero, id_eq]
    | succ k ih =>
      ext s
      simp only [Function.iterate_succ_apply', Function.comp_apply]
      rw [intertwines, ih]
  have v_eq : v ∘ mask = (fun u => if u=t then (1:ℤ) else 0) := by
    ext u
    simp [v, masks_injective.eq_iff]
  exact congrFun ((iter n).trans (congrArg (advance^[n]) v_eq)) s

end KnechtSphinx


namespace KnechtCover
open Finset
variable {α : Type*} [DecidableEq α]

def partials (A : Finset (Finset α)) (B : Finset α) : Finset (Finset (Finset α)) :=
  A.powerset.filter fun s => s.biUnion id ⊆ B ∧
    ∀ t ∈ s, ∀ u ∈ s, t ≠ u → Disjoint t u

theorem mem_partials {A : Finset (Finset α)} {B : Finset α} {s : Finset (Finset α)} :
    s ∈ partials A B ↔ s ⊆ A ∧ s.biUnion id ⊆ B ∧
      ∀ t ∈ s, ∀ u ∈ s, t ≠ u → Disjoint t u := by simp [partials]

private theorem area_mono {u v : Finset (Finset α)} (h : u ⊆ v) : u.biUnion id ⊆ v.biUnion id := by
  intro x hx
  obtain ⟨t,ht,xt⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨t,h ht,xt⟩

theorem glue_partial {A D : Finset (Finset α)} {B : Finset α} {u v : Finset (Finset α)}
    (hu : u ∈ partials A B) (hv : v ∈ family D (B \ u.biUnion id)) :
    u ∪ v ∈ family (A∪D) B := by
  obtain ⟨au,ub,du⟩ := mem_partials.mp hu
  obtain ⟨dv,vb,dd⟩ := mem_family.mp hv
  have mixed {a b} (ha : a ∈ u) (hb : b ∈ v) : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro x xa xb
    have h := tile_subset hv hb xb
    exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨a,ha,xa⟩)
  apply mem_family.mpr
  refine ⟨union_subset_union au dv,?_,?_⟩
  · rw [union_biUnion, vb]
    exact union_sdiff_of_subset ub
  · intro a ha b hb ne
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact du a ha b hb ne
    · exact mixed ha hb
    · exact (mixed hb ha).symm
    · exact dd a ha b hb ne

theorem split_partial {A D : Finset (Finset α)} {B : Finset α} {s : Finset (Finset α)}
    (sep : Disjoint A D) (hs : s ∈ family (A∪D) B) :
    (s∩A ∈ partials A B) ∧ (s∩D ∈ family D (B \ (s∩A).biUnion id)) := by
  obtain ⟨ss,area,dis⟩ := mem_family.mp hs
  constructor
  · apply mem_partials.mpr
    exact ⟨inter_subset_right,area ▸ area_mono inter_subset_left,
      fun a ha b hb => dis a (mem_inter.mp ha).1 b (mem_inter.mp hb).1⟩
  · apply mem_family.mpr
    refine ⟨inter_subset_right,?_,fun a ha b hb => dis a (mem_inter.mp ha).1 b (mem_inter.mp hb).1⟩
    ext x
    simp only [mem_biUnion, mem_inter, mem_sdiff, id_eq]
    constructor
    · rintro ⟨t,⟨ts,td⟩,xt⟩
      refine ⟨tile_subset hs ts xt,?_⟩
      rintro ⟨q,⟨qs,qa⟩,xq⟩
      have hne : q ≠ t := fun h => Finset.disjoint_left.mp sep qa (h ▸ td)
      exact Finset.disjoint_left.mp (dis q qs t ts hne) xq xt
    · rintro ⟨xb,notA⟩
      rw [←area,mem_biUnion] at xb
      obtain ⟨t,ts,xt⟩ := xb
      refine ⟨t,⟨ts,?_⟩,xt⟩
      rcases mem_union.mp (ss ts) with ta|td
      · exact (notA ⟨t,⟨ts,ta⟩,xt⟩).elim
      · exact td

theorem cut_count (A D : Finset (Finset α)) (B : Finset α) (sep : Disjoint A D) :
    (family (A∪D) B).card =
      ∑ u ∈ partials A B, (family D (B \ u.biUnion id)).card := by
  classical
  let pairs := (partials A B).sigma fun u => family D (B \ u.biUnion id)
  suffices pairs.card = (family (A∪D) B).card by simpa [pairs] using this.symm
  have recover {u v : Finset (Finset α)} (hu : u ⊆ A) (hv : v ⊆ D) :
      (u∪v)∩A = u ∧ (u∪v)∩D = v := by
    constructor <;> ext x <;> simp only [mem_inter,mem_union]
    · exact ⟨fun h => h.1.resolve_right (fun hx => Finset.disjoint_left.mp sep h.2 (hv hx)),
        fun h => ⟨Or.inl h,hu h⟩⟩
    · exact ⟨fun h => h.1.resolve_left (fun hx => Finset.disjoint_left.mp sep (hu hx) h.2),
        fun h => ⟨Or.inr h,hv h⟩⟩
  apply Finset.card_bij (fun z _ => z.1∪z.2)
  · rintro ⟨u,v⟩ hz
    obtain ⟨hu,hv⟩ := mem_sigma.mp hz
    exact glue_partial hu hv
  · rintro ⟨u,v⟩ hz ⟨u',v'⟩ hy eq
    obtain ⟨hu,hv⟩ := mem_sigma.mp hz
    obtain ⟨hu',hv'⟩ := mem_sigma.mp hy
    obtain ⟨ru,rv⟩ := recover (mem_partials.mp hu).1 (mem_family.mp hv).1
    obtain ⟨ru',rv'⟩ := recover (mem_partials.mp hu').1 (mem_family.mp hv').1
    change u∪v=u'∪v' at eq
    rw [eq,ru'] at ru
    rw [eq,rv'] at rv
    change u'=u at ru
    change v'=v at rv
    subst u'; subst v'; rfl
  · intro s hs
    obtain ⟨ha,hd⟩ := split_partial sep hs
    refine ⟨⟨s∩A,s∩D⟩,mem_sigma.mpr ⟨ha,hd⟩,?_⟩
    change (s∩A)∪(s∩D)=s
    rw [←inter_union_distrib_left, inter_eq_left.mpr (mem_family.mp hs).1]

end KnechtCover


namespace KnechtCover
open Finset
variable {α : Type*} [DecidableEq α]

theorem independent_count (A D : Finset (Finset α)) (X Y : Finset α)
    (tileSep : Disjoint A D) (cellSep : Disjoint X Y)
    (inX : ∀ t ∈ A, t ⊆ X) (inY : ∀ t ∈ D, t ⊆ Y) :
    (family (A ∪ D) (X ∪ Y)).card = (family A X).card * (family D Y).card := by
  classical
  rw [←card_product, eq_comm]
  apply Finset.card_bij (fun z _ => z.1 ∪ z.2)
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨au,ux,du⟩ := mem_family.mp hu
    have hu' : u ∈ partials A (X∪Y) := mem_partials.mpr
      ⟨au,ux ▸ subset_union_left,du⟩
    apply glue_partial hu'
    rw [ux, union_sdiff_left, sdiff_eq_self_of_disjoint cellSep.symm]
    exact hv
  · rintro ⟨u,v⟩ hab ⟨u',v'⟩ hcd he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hab
    obtain ⟨h₃,h₄⟩ := mem_product.mp hcd
    have recover {u v : Finset (Finset α)} (hu : u ∈ family A X) (hv : v ∈ family D Y) :
        (u∪v)∩A = u ∧ (u∪v)∩D = v := by
      have us := (mem_family.mp hu).1
      have vs := (mem_family.mp hv).1
      constructor <;> ext x <;> simp only [mem_inter,mem_union]
      · exact ⟨fun h => h.1.resolve_right (fun h' => Finset.disjoint_left.mp tileSep h.2 (vs h')),
          fun h => ⟨Or.inl h,us h⟩⟩
      · exact ⟨fun h => h.1.resolve_left (fun h' => Finset.disjoint_left.mp tileSep (us h') h.2),
          fun h => ⟨Or.inr h,vs h⟩⟩
    apply Prod.ext
    · exact (recover h₁ h₂).1.symm.trans ((congrArg (· ∩ A) he).trans (recover h₃ h₄).1)
    · exact (recover h₁ h₂).2.symm.trans ((congrArg (· ∩ D) he).trans (recover h₃ h₄).2)
  · intro s hs
    have part (C E : Finset (Finset α)) (P Q : Finset α)
        (all : s ∈ family (C∪E) (P∪Q)) (dj : Disjoint P Q)
        (ins : ∀ t ∈ C, t ⊆ P) (out : ∀ t ∈ E, t ⊆ Q) :
        s ∩ C ∈ family C P := by
      obtain ⟨sub,un,dis⟩ := mem_family.mp all
      apply mem_family.mpr
      refine ⟨inter_subset_right,?_,fun a ha b hb => dis a (mem_inter.mp ha).1 b (mem_inter.mp hb).1⟩
      ext x
      constructor
      · intro h
        obtain ⟨t,ht,xt⟩ := mem_biUnion.mp h
        exact ins _ (mem_inter.mp ht).2 xt
      · intro h
        obtain ⟨t,ht,xt⟩ := mem_biUnion.mp (un ▸ mem_union_left Q h)
        rcases mem_union.mp (sub ht) with tc|te
        · exact mem_biUnion.mpr ⟨t,mem_inter.mpr ⟨ht,tc⟩,xt⟩
        · exact (Finset.disjoint_left.mp dj h (out _ te xt)).elim
    refine ⟨(s∩A,s∩D), mem_product.mpr ⟨part A D X Y hs cellSep inX inY,
        part D A Y X (by simpa [union_comm] using hs) cellSep.symm inY inX⟩,?_⟩
    change (s∩A)∪(s∩D)=s
    rw [←inter_union_distrib_left, inter_eq_left.mpr (mem_family.mp hs).1]

end KnechtCover


namespace KnechtCover
open Finset
variable {α : Type*} [DecidableEq α]

theorem pool_congr {A D : Finset (Finset α)} {R : Finset α}
    (same : ∀ t ⊆ R, t ∈ A ↔ t ∈ D) : family A R = family D R := by
  ext s
  constructor <;> intro hs
  · obtain ⟨sub,area,dis⟩ := mem_family.mp hs
    exact mem_family.mpr ⟨fun t ht => (same t (tile_subset hs ht)).mp (sub ht),area,dis⟩
  · obtain ⟨sub,area,dis⟩ := mem_family.mp hs
    exact mem_family.mpr ⟨fun t ht => (same t (tile_subset hs ht)).mpr (sub ht),area,dis⟩

theorem board_support {A : Finset (Finset α)} {R X : Finset α}
    (hA : ∀ t ∈ A, t ⊆ X) (h : (family A R).Nonempty) : R ⊆ X := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨sub,area,_⟩ := mem_family.mp hs
  rw [←area]
  intro p hp
  obtain ⟨t,ht,pt⟩ := mem_biUnion.mp hp
  exact hA t (sub ht) pt

theorem split_supports (A D : Finset (Finset α)) (X Y R : Finset α)
    (tileSep : Disjoint A D) (cellSep : Disjoint X Y)
    (inX : ∀ t ∈ A, t ⊆ X) (inY : ∀ t ∈ D, t ⊆ Y) (covered : R ⊆ X∪Y) :
    (family (A∪D) R).card = (family A (R∩X)).card * (family D (R∩Y)).card := by
  classical
  let a := A.filter (· ⊆ R)
  let d := D.filter (· ⊆ R)
  have ha : family A (R∩X) = family a (R∩X) := pool_congr (fun t ht => by
    simp [a,ht.trans inter_subset_left])
  have hd : family D (R∩Y) = family d (R∩Y) := pool_congr (fun t ht => by
    simp [d,ht.trans inter_subset_left])
  have h : family (A∪D) R = family (a∪d) R := pool_congr (fun t ht => by simp [a,d,ht])
  rw [ha,hd,h]
  have sides : (R∩X)∪(R∩Y)=R := by rw [←inter_union_distrib_left,inter_eq_left.mpr covered]
  conv_lhs => rw [←sides]
  apply independent_count
  · exact tileSep.mono (filter_subset ..) (filter_subset ..)
  · exact cellSep.mono inter_subset_right inter_subset_right
  · intro t ht
    obtain ⟨mem,sub⟩ := mem_filter.mp ht
    exact subset_inter sub (inX t mem)
  · intro t ht
    obtain ⟨mem,sub⟩ := mem_filter.mp ht
    exact subset_inter sub (inY t mem)

theorem three_supports (A D F : Finset (Finset α)) (X Y Z R : Finset α)
    (h₁ : Disjoint A D) (h₂ : Disjoint A F) (h₃ : Disjoint D F)
    (g₁ : Disjoint X Y) (g₂ : Disjoint X Z) (g₃ : Disjoint Y Z)
    (inX : ∀ t ∈ A, t ⊆ X) (inY : ∀ t ∈ D, t ⊆ Y) (inZ : ∀ t ∈ F, t ⊆ Z)
    (covered : R ⊆ X∪(Y∪Z)) :
    (family (A∪(D∪F)) R).card =
      (family A (R∩X)).card * ((family D (R∩Y)).card * (family F (R∩Z)).card) := by
  have both {t} (ht : t∈D∪F) : t ⊆ Y∪Z := by
    rcases mem_union.mp ht with hd|hf
    · exact (inY t hd).trans subset_union_left
    · exact (inZ t hf).trans subset_union_right
  rw [split_supports A (D∪F) X (Y∪Z) R (disjoint_union_right.mpr ⟨h₁,h₂⟩)
    (disjoint_union_right.mpr ⟨g₁,g₂⟩) inX (fun _ h => both h) covered]
  rw [split_supports D F Y Z (R∩(Y∪Z)) h₃ g₃ inY inZ inter_subset_right]
  simp [inter_assoc]
end KnechtCover

namespace KnechtGeometry
open Finset OMA.S_oeis_a366704
def straight (L u v : ℤ) : Prop := v < 4 ∧ 7 ≤ u ∧ u < L-7
def corner (u v e : ℤ) : Prop := (u < 4 ∨ v < 4) ∧ (4 ≤ v ∨ u < 7) ∧ (4 ≤ u ∨ u+v+e ≤ 7)

def region (L u v w e : ℤ) : Fin 6 → Prop :=
  ![straight L u v, straight L v w, straight L w u, corner u v e, corner v w e, corner w u e]

private theorem exactly_one {L u v w e : ℤ} (big : 18 ≤ L) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (he : 1 ≤ e) (he' : e ≤ 2) (sum : u+v+w+e=L)
    (thin : u<4 ∨ v<4 ∨ w<4) : ∃! i, region L u v w e i := by
  have separate (i j : Fin 6) (a : region L u v w e i) (b : region L u v w e j) : i=j := by
    fin_cases i <;> fin_cases j <;> simp [region, straight, corner] at a b ⊢ <;> omega
  have any : straight L u v ∨ straight L v w ∨ straight L w u ∨
      corner u v e ∨ corner v w e ∨ corner w u e := by unfold straight corner; omega
  obtain h|h|h|h|h|h := any
  · exact ⟨0,h,fun j hj => separate _ _ hj h⟩
  · exact ⟨1,h,fun j hj => separate _ _ hj h⟩
  · exact ⟨2,h,fun j hj => separate _ _ hj h⟩
  · exact ⟨3,h,fun j hj => separate _ _ hj h⟩
  · exact ⟨4,h,fun j hj => separate _ _ hj h⟩
  · exact ⟨5,h,fun j hj => separate _ _ hj h⟩

def atRegion (n : ℕ) (p : Point) := region ((n:ℤ)+12) (p.1/3) (p.2/3)
  ((3*((n:ℤ)+12)-p.1-p.2)/3) (p.1%3)

theorem frame_partition {n : ℕ} (hn : 6 ≤ n) {p : Point} (hp : p ∈ frame n) :
    ∃! i, atRegion n p i := by
  obtain ⟨hx,hy,he,hnz,hs,ht⟩ := (mem_frame_iff ..).mp hp
  apply exactly_one <;> omega

end KnechtGeometry

namespace KnechtGeometry
open Finset OMA.S_oeis_a366704
def U (p : Point) : ℤ := p.1/3
def V (p : Point) : ℤ := p.2/3
def W (L : ℤ) (p : Point) : ℤ := (3*L-p.1-p.2)/3

private theorem all_spans : ∀ g : Pose, ∀ p ∈ sphinx, ∀ q ∈ sphinx,
    |U (orient g p) - U (orient g q)| ≤ 2 ∧
    |V (orient g p) - V (orient g q)| ≤ 2 ∧
    |W 0 (orient g p) - W 0 (orient g q)| ≤ 2 := by decide +kernel

theorem tile_spans {g : Pose} {d p q : Point} (hp : p ∈ tile g d) (hq : q ∈ tile g d) (L : ℤ) :
    |U p - U q| ≤ 2 ∧ |V p - V q| ≤ 2 ∧ |W L p - W L q| ≤ 2 := by
  obtain ⟨p,ap,rfl⟩ := mem_image.mp hp
  obtain ⟨q,aq,rfl⟩ := mem_image.mp hq
  obtain ⟨a,b,c⟩ := all_spans g p ap q aq
  simp only [U,V,W,move, mul_zero, zero_sub] at *
  rw [abs_le] at a b c
  constructor
  · rw [abs_le]; omega
  constructor <;> rw [abs_le] <;> omega

def rotate (L : ℤ) (p : Point) : Point := (p.2,3*L-p.1-p.2)

private theorem cyclic_pose (g : Pose) : ∃ h : Pose, ∀ p : Point,
    orient h p = ((orient g p).2, -(orient g p).1-(orient g p).2) := by
  obtain ⟨i,b⟩ := g
  refine ⟨(⟨(i.val+4)%6,Nat.mod_lt _ (by decide)⟩,b),?_⟩
  intro p
  fin_cases i <;> cases b <;> ext <;> simp [orient,turn,Function.iterate_succ_apply'] <;> ring

theorem rotate_tile (L : ℤ) (g : Pose) (d : Point) : ∃ h e,
    (tile g d).image (rotate L) = tile h e := by
  obtain ⟨h,hh⟩ := cyclic_pose g
  refine ⟨h,(d.2,L-d.1-d.2),?_⟩
  rw [tile, Finset.image_image]
  apply Finset.image_congr
  intro p _
  ext <;> simp [rotate,move,hh]
  ring

theorem rotate_mem_frame {n : ℕ} {p : Point} :
    rotate ((n:ℤ)+12) p ∈ frame n ↔ p ∈ frame n := by
  rw [mem_frame_iff, mem_frame_iff]
  dsimp [rotate]
  have hr : p.1%3=0 ∨ p.1%3=1 ∨ p.1%3=2 := by omega
  have hs : p.2%3=0 ∨ p.2%3=1 ∨ p.2%3=2 := by omega
  rcases hr with hr|hr|hr <;> rcases hs with hs|hs|hs <;> omega
end KnechtGeometry


namespace KnechtGeometry
open OMA.S_oeis_a366704

def Phase (p : Point) := p.1%3
def Side (n : ℕ) : ℤ := (n:ℤ)+12

theorem cell_coords {p : Point} {n : ℕ} (hp : p ∈ frame n) :
    0 ≤ U p ∧ 0 ≤ V p ∧ 0 ≤ W (Side n) p ∧ 1 ≤ Phase p ∧ Phase p ≤ 2 ∧
    U p + V p + W (Side n) p + Phase p = Side n ∧
    (U p < 4 ∨ V p < 4 ∨ W (Side n) p < 4) := by
  obtain ⟨a,b,c,d,e,f⟩ := (mem_frame_iff ..).mp hp
  dsimp [U,V,W,Side,Phase]
  have h : p.1%3=1 ∨ p.1%3=2 := by omega
  rcases h with h|h <;> omega

def stripPoint (c b : ℕ) : Point :=
  (3*((c:ℤ)+7)+((b:ℤ)%2+1),3*((b:ℤ)/2)+((b:ℤ)%2+1))

private theorem strip_point_mem {n c b : ℕ} (hc : c<n-2) (hb : b<8) (hn : 6≤n) :
    stripPoint c b ∈ frame n ∧ straight (Side n) (U (stripPoint c b)) (V (stripPoint c b)) := by
  rw [mem_frame_iff]
  dsimp [U,V,straight,Side,stripPoint]
  have h : (b:ℤ)%2=0 ∨ (b:ℤ)%2=1 := by omega
  rcases h with h|h <;> omega

def stripEquiv (n : ℕ) (hn : 6 ≤ n) : Fin (n-2) × Fin 8 ≃
    {p : Point // p ∈ frame n ∧ straight (Side n) (U p) (V p)} where
  toFun q := ⟨stripPoint q.1.val q.2.val,strip_point_mem q.1.isLt q.2.isLt hn⟩
  invFun p := (
    ⟨((U p.val)-7).toNat,by have h := p.property.2; unfold straight Side at h; omega⟩,
    ⟨(2*V p.val+Phase p.val-1).toNat,by
      obtain ⟨_,hv,_,he,he',_⟩ := cell_coords p.property.1
      have h := p.property.2; unfold straight at h; omega⟩)
  left_inv q := by
    rcases q with ⟨⟨c,hc⟩,⟨b,hb⟩⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp [U,V,Phase,stripPoint] <;> omega
  right_inv p := by
    obtain ⟨p,hp,h⟩ := p
    have h' := (mem_frame_iff ..).mp hp
    obtain ⟨hu,hv,hw,he,he',_⟩ := cell_coords hp
    have hU : 7 ≤ p.1/3 := h.2.1
    have hV : 0 ≤ p.2/3 := hv
    have rr : p.1%3 = p.2%3 := h'.2.2.1
    have phase : p.1%3=1 ∨ p.1%3=2 := by change 1 ≤ p.1%3 at he; omega
    apply Subtype.ext
    dsimp [stripPoint,U,V,Phase] at *
    apply Prod.ext <;> dsimp <;> rcases phase with ph|ph <;> omega

end KnechtGeometry

namespace KnechtGeometry
open OMA.S_oeis_a366704 KnechtCover Finset

noncomputable def zone (n : ℕ) (i : Fin 3) : Finset Point := by
  classical
  exact (frame n).filter fun p => atRegion n p ⟨i.val,by omega⟩

def longitudinal (n : ℕ) (p : Point) : Fin 3 → ℤ := ![U p,V p,W (Side n) p]

noncomputable def middle (n : ℕ) (i : Fin 3) : Finset (Finset Point) := by
  classical
  exact (placements n).filter fun t => t ⊆ zone n i ∧ ∃ p ∈ t, longitudinal n p i < Side n-9

noncomputable def middles (n : ℕ) := middle n 0 ∪ (middle n 1 ∪ middle n 2)
noncomputable def zones (n : ℕ) := zone n 0 ∪ (zone n 1 ∪ zone n 2)
noncomputable def boundary (n : ℕ) := placements n \ middles n

theorem zone_sep {n : ℕ} (hn : 6 ≤ n) {i j : Fin 3} (ne : i ≠ j) :
    Disjoint (zone n i) (zone n j) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hi hj
  obtain ⟨hf,hi⟩ := mem_filter.mp hi
  obtain ⟨_,hj⟩ := mem_filter.mp hj
  obtain ⟨k,_,uniq⟩ := frame_partition hn hf
  have a := (uniq _ hi).trans (uniq _ hj).symm
  exact ne (Fin.ext (congrArg (fun v : Fin 6 => v.val) a))

theorem middle_in {n : ℕ} {i : Fin 3} {t : Finset Point} (ht : t ∈ middle n i) :
    t ⊆ zone n i := (mem_filter.mp ht).2.1

theorem middle_sep {n : ℕ} (hn : 6 ≤ n) {i j : Fin 3} (ne : i ≠ j) :
    Disjoint (middle n i) (middle n j) := by
  classical
  apply Finset.disjoint_left.mpr
  intro t ht hj
  obtain ⟨p,hp,_⟩ := (mem_filter.mp ht).2.2
  exact Finset.disjoint_left.mp (zone_sep hn ne) (middle_in ht hp) (middle_in hj hp)

theorem middles_sub (n : ℕ) : middles n ⊆ placements n := by
  apply union_subset (filter_subset ..)
  exact union_subset (filter_subset ..) (filter_subset ..)

theorem cut_frame (n : ℕ) (hn : 6 ≤ n) :
    a n = ∑ u ∈ partials (boundary n) (frame n),
      let R := frame n \ u.biUnion id
      if R ⊆ zones n then
        (family (middle n 0) (R∩zone n 0)).card *
        ((family (middle n 1) (R∩zone n 1)).card * (family (middle n 2) (R∩zone n 2)).card)
      else 0 := by
  classical
  rw [source_count]
  have split : boundary n ∪ middles n = placements n := sdiff_union_of_subset (middles_sub n)
  conv_lhs => rw [←split]
  have sep : Disjoint (boundary n) (middles n) := Finset.disjoint_left.mpr (fun _ ht hi => (mem_sdiff.mp ht).2 hi)
  rw [cut_count _ _ _ sep]
  apply sum_congr rfl
  intro u _
  dsimp only
  split_ifs with h
  · apply three_supports
    · exact middle_sep hn (by decide)
    · exact middle_sep hn (by decide)
    · exact middle_sep hn (by decide)
    · exact zone_sep hn (by decide)
    · exact zone_sep hn (by decide)
    · exact zone_sep hn (by decide)
    · exact fun _ ht => middle_in ht
    · exact fun _ ht => middle_in ht
    · exact fun _ ht => middle_in ht
    · exact h
  · by_contra nz
    apply h
    apply board_support (A := middles n) _ (Finset.card_pos.mp (Nat.pos_of_ne_zero nz))
    intro t ht
    rcases mem_union.mp ht with h₀|h'
    · exact (middle_in h₀).trans subset_union_left
    rcases mem_union.mp h' with h₁|h₂
    · exact (middle_in h₁).trans (subset_union_left.trans subset_union_right)
    · exact (middle_in h₂).trans (subset_union_right.trans subset_union_right)

end KnechtGeometry


namespace KnechtSphinx
open Finset

/-- A choice retains the order of the input list of physical tile masks. -/
def groups : List ℕ → ℕ → List (List ℕ × ℕ)
  | [],s => [([],s)]
  | a::ts,s => groups ts s ++ if (s &&& a)=0 then
      (groups ts (s ||| a)).map (fun z => (a::z.1,z.2)) else []

theorem complete_groups {ts xs : List ℕ} (sub : xs.Sublist ts)
    (pair : xs.Pairwise (fun a b => a &&& b = 0))
    (s : ℕ) (free : ∀ a ∈ xs, s &&& a = 0) :
    (xs,xs.foldl (· ||| ·) s) ∈ groups ts s := by
  induction sub generalizing s with
  | slnil => simp [groups]
  | cons a sub ih => exact List.mem_append_left _ (ih pair s free)
  | cons_cons a sub ih =>
    rw [List.pairwise_cons] at pair
    simp only [groups, free a List.mem_cons_self, if_true, List.foldl_cons, List.mem_append, List.mem_map]
    right
    exact ⟨_, ih pair.2 (s ||| a) (fun b hb => by
      rw [Nat.and_or_distrib_right,free b (List.mem_cons_of_mem _ hb),pair.1 b hb,Nat.zero_or]),rfl⟩

theorem sound_groups {ts xs : List ℕ} {s u : ℕ} (h : (xs,u) ∈ groups ts s) :
    xs.Sublist ts ∧ xs.Pairwise (fun a b => a &&& b=0) ∧
    (∀ a ∈ xs, s &&& a=0) ∧ u=xs.foldl (· ||| ·) s := by
  induction ts generalizing s xs u with
  | nil =>
    simp [groups] at h
    obtain ⟨rfl,rfl⟩ := h
    simp
  | cons a ts ih =>
    rw [groups,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨subl,pair,free,un⟩ := ih h
      exact ⟨subl.cons a,pair,free,un⟩
    · split at h
      next ha =>
        obtain ⟨⟨l,v⟩,hm,eq⟩ := List.mem_map.mp h
        simp only [Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        obtain ⟨subl,pair,free,un⟩ := ih hm
        have hh (b) (hb : b∈l) : s &&& b=0 ∧ a &&& b=0 := by
          have e := free b hb
          rwa [Nat.and_or_distrib_right, Nat.or_eq_zero_iff] at e
        refine ⟨subl.cons_cons a,List.pairwise_cons.mpr ⟨fun b hb => (hh b hb).2,pair⟩,?_,un⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact ha
        · exact (hh b hb).1
      next => simp at h

/-- Tiles starting in either of the two columns immediately preceding the cut and reaching it.
Column indices −2,−1,0,1 are stored locally as 0,1,2,3. -/
def incomingTiles : List ℕ :=
  (compactTiles.filter (· ≥ 65536)) ++ ((compactTiles.map (· * 256)).filter (· ≥ 65536))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem incoming_table :
    ((groups incomingTiles 0).map (fun z => z.2 / 65536)).toFinset = Finset.univ.image mask := by
  decide +kernel

theorem entrance_iff (m : ℕ) : (∃ s : State, mask s=m) ↔
    ∃ xs : List ℕ, xs.Sublist incomingTiles ∧ xs.Pairwise (fun a b => a &&& b=0) ∧
      xs.foldl (· ||| ·) 0 / 65536=m := by
  have eq := Finset.ext_iff.mp incoming_table m
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and] at eq
  constructor
  · intro h
    obtain ⟨⟨xs,v⟩,hm,rfl⟩ := eq.mpr h
    obtain ⟨sub,pair,_,rfl⟩ := sound_groups hm
    exact ⟨xs,sub,pair,rfl⟩
  · rintro ⟨xs,sub,pair,rfl⟩
    apply eq.mp
    exact ⟨_,complete_groups sub pair 0 (by simp),rfl⟩

end KnechtSphinx


namespace KnechtSphinx
open Finset

def exits (s : ℕ) : Finset (List ℕ × ℕ) :=
  (((groups compactTiles s).filter (fun z => z.2%256=255)).map (fun z => (z.1,z.2/256))).toFinset

theorem exit_iff (b : List ℕ) (s t : ℕ) : (b,t) ∈ exits s ↔
    b.Sublist compactTiles ∧ b.Pairwise (fun a c => a &&& c=0) ∧
    (∀ a ∈ b, s &&& a=0) ∧ (b.foldl (· ||| ·) s)%256=255 ∧
    (b.foldl (· ||| ·) s)/256=t := by
  simp only [exits, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a,v,⟨hm,full⟩,rfl,rfl⟩
    obtain ⟨sub,pair,free,rfl⟩ := sound_groups hm
    exact ⟨sub,pair,free,full,rfl⟩
  · rintro ⟨sub,pair,free,full,rfl⟩
    exact ⟨_,_,⟨complete_groups sub pair _ free,full⟩,rfl,rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem exit_transfer : ∀ s : State,
    (exits (mask s)).val.map Prod.snd = ((↑(neighbors s):Multiset State).map mask) := by decide +kernel

def routes : ℕ → ℕ → ℕ → Finset (List (List ℕ))
  | 0,s,t => if s=t then {[]} else ∅
  | k+1,s,t => (exits s).biUnion fun e => (routes k e.2 t).image (e.1::·)

theorem routes_cons (k s t : ℕ) (b : List ℕ) (xs : List (List ℕ)) :
    b::xs ∈ routes (k+1) s t ↔ ∃ u, (b,u) ∈ exits s ∧ xs ∈ routes k u t := by
  simp [routes,Prod.exists]

theorem route_step (k s t : ℕ) : (routes (k+1) s t).card =
    ∑ e ∈ exits s, (routes k e.2 t).card := by
  rw [routes,card_biUnion]
  · apply sum_congr rfl
    intro e _
    apply card_image_of_injective
    exact List.cons_injective (a:=e.1)
  · rintro ⟨a,i⟩ ha ⟨b,j⟩ hb ne
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨v,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨w,_,eq⟩ := mem_image.mp h₂
    have ab : b=a := (List.cons.inj eq).1
    subst b
    have hi := ((exit_iff a s i).mp ha).2.2.2.2
    have hj := ((exit_iff a s j).mp hb).2.2.2.2
    exact ne (Prod.ext rfl (hi.symm.trans hj))

private theorem push (s : State) (v : ℕ → ℤ) :
    (∑ e ∈ exits (mask s), v e.2) = advance (v ∘ mask) s := by
  have h := congrArg (fun m : Multiset ℕ => (m.map v).sum) (exit_transfer s)
  simpa only [Multiset.map_map,advance,Finset.sum_map_val,Function.comp_apply] using h

theorem route_walk (k : ℕ) (s t : State) :
    ((routes k (mask s) (mask t)).card : ℤ) = physicalWalk k (mask s) (mask t) := by
  rw [physical_agrees]
  induction k generalizing s with
  | zero =>
    rw [← physical_agrees]
    by_cases h : mask s=mask t <;> simp [routes,physicalWalk,h]
  | succ k ih =>
    rw [route_step,Nat.cast_sum,push s (fun u => ((routes k u (mask t)).card:ℤ))]
    have he : ((fun u : ℕ => ((routes k u (mask t)).card:ℤ)) ∘ mask) = fun u => walk k u t :=
      funext ih
    rw [he]
    exact (congrFun (Function.iterate_succ_apply' advance k (fun u => if u=t then (1:ℤ) else 0)) s).symm

end KnechtSphinx


namespace KnechtGeometry
open Finset KnechtCover OMA.S_oeis_a366704

def localView (L : ℤ) (p : Point) : Fin 3 → Point := ![p,rotate L p,rotate L (rotate L p)]
def pad (p : Point) : Prop :=
  (V p < 4 ∧ U p < 9) ∨ (U p < 4 ∧ U p + V p ≤ 9 - Phase p)
def terminal (p : Point) : Prop := U p < 4 ∧ 7 < U p + V p + Phase p ∧ U p + V p + Phase p ≤ 9
def central (p : Point) : Prop := corner (U p) (V p) (Phase p)
def cornerRule (t : Finset Point) : Prop :=
  (∀ p ∈ t, pad p) ∧ ((∃ p ∈ t, central p) ∨ (∀ p ∈ t, terminal p))

private theorem cyclic_coords (L : ℤ) (p : Point) :
    U (rotate L p)=V p ∧ V (rotate L p)=W L p ∧ W L (rotate L p)=U p := by
  dsimp [U,V,W,rotate]; omega
private theorem cyclic_phase {n : ℕ} {p : Point} (hp : p ∈ frame n) :
    Phase (rotate (Side n) p)=Phase p := ((mem_frame_iff ..).mp hp).2.2.1.symm

def Rgn (n : ℕ) (i : Fin 3) (p : Point) : Prop := atRegion n p ⟨i.val,by omega⟩
def Crn (n : ℕ) (i : Fin 3) (p : Point) : Prop := atRegion n p ⟨3+i.val,by omega⟩
theorem zone_iff {n i p} : p ∈ zone n i ↔ p ∈ frame n ∧ Rgn n i p := by classical exact mem_filter

private theorem as_cases {n p} (hp : p ∈ frame n) (hn : 6 ≤ n) :
    (∃ i, Rgn n i p) ∨ ∃ i, Crn n i p := by
  obtain ⟨k,hk,_⟩ := frame_partition hn hp
  fin_cases k
  · exact Or.inl ⟨0,hk⟩
  · exact Or.inl ⟨1,hk⟩
  · exact Or.inl ⟨2,hk⟩
  · exact Or.inr ⟨0,hk⟩
  · exact Or.inr ⟨1,hk⟩
  · exact Or.inr ⟨2,hk⟩

theorem same_strip {n t} (ht : t ∈ placements n)
    {p q : Point} (hp : p ∈ t) (hq : q ∈ t) (i j : Fin 3)
    (hi : Rgn n i p) (hj : Rgn n j q) : i=j := by
  obtain ⟨sub,g,d,rfl⟩ := (mem_placements_iff ..).mp ht
  obtain ⟨hu,hv,hw,he,hh,eq,_⟩ := cell_coords (sub hp)
  obtain ⟨hu',hv',hw',he',hh',eq',_⟩ := cell_coords (sub hq)
  obtain ⟨a,b,c⟩ := tile_spans hp hq (Side n)
  rw [abs_le] at a b c
  change region (Side n) (U p) (V p) (W (Side n) p) (Phase p) ⟨i.val,by omega⟩ at hi
  change region (Side n) (U q) (V q) (W (Side n) q) (Phase q) ⟨j.val,by omega⟩ at hj
  fin_cases i <;> fin_cases j <;> simp [region,straight] at hi hj ⊢ <;> omega

theorem view_frame {n p} (i : Fin 3) (h : p ∈ frame n) : localView (Side n) p i ∈ frame n := by
  fin_cases i
  · exact h
  · exact rotate_mem_frame.mpr h
  · exact rotate_mem_frame.mpr (rotate_mem_frame.mpr h)

theorem view_central {n p} (hp : p∈frame n) (i : Fin 3) :
    Crn n i p ↔ central (localView (Side n) p i) := by
  have c := cyclic_coords (Side n) p
  have d := cyclic_coords (Side n) (rotate (Side n) p)
  have e := cyclic_phase hp
  have f := cyclic_phase (p := rotate (Side n) p) (rotate_mem_frame.mpr hp)
  change region (Side n) (U p) (V p) (W (Side n) p) (Phase p) ⟨3+i.val,by omega⟩ ↔ central (localView (Side n) p i)
  fin_cases i <;> simp [region,central,localView,c.1,c.2.1,c.2.2,d.1,d.2.1,e,f]

def opposite (i : Fin 3) : Fin 3 := ⟨(3-i.val)%3,by omega⟩

theorem reverse_view (L : ℤ) (p : Point) (i : Fin 3) :
    localView L (localView L p i) (opposite i)=p := by
  fin_cases i <;> apply Prod.ext <;> simp [localView,opposite,rotate] <;> ring

theorem opposite_twice (i : Fin 3) : opposite (opposite i)=i := by fin_cases i <;> decide

def viewEquiv (n : ℕ) (i : Fin 3) : Point ≃ Point where
  toFun p := localView (Side n) p i
  invFun p := localView (Side n) p (opposite i)
  left_inv p := reverse_view .. 
  right_inv p := by simpa only [opposite_twice] using reverse_view (Side n) p (opposite i)

def readTile (n : ℕ) (i : Fin 3) (t : Finset Point) :=
  t.image (fun p => localView (Side n) p i)

theorem tile_recover (n : ℕ) (i : Fin 3) (t : Finset Point) :
    readTile n (opposite i) (readTile n i t)=t := by
  simp [readTile,Finset.image_image,Function.comp_def,reverse_view]

theorem read_placement {n t} (ht : t∈placements n) (i : Fin 3) :
    readTile n i t ∈ placements n := by
  obtain ⟨sub,g,d,rfl⟩ := (mem_placements_iff ..).mp ht
  apply (mem_placements_iff ..).mpr
  constructor
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact view_frame i (sub hp)
  · obtain ⟨a,b,h⟩ := rotate_tile (Side n) g d
    obtain ⟨c,e,j⟩ := rotate_tile (Side n) a b
    fin_cases i
    · exact ⟨g,d,by simp [readTile,localView]⟩
    · exact ⟨a,b,h⟩
    · refine ⟨c,e,?_⟩
      change (tile g d).image (fun p => rotate (Side n) (rotate (Side n) p))=tile c e
      rw [←j,←h,Finset.image_image]; rfl

private def relaxed (p : Point) := 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (U p<4 ∨ V p<4 ∨ 15≤U p+V p+Phase p)
private instance (p : Point) : Decidable (relaxed p) := inferInstanceAs (Decidable (_∧_))
private instance (p : Point) : Decidable (central p) := inferInstanceAs (Decidable (_∧_))
private instance (p : Point) : Decidable (pad p) := inferInstanceAs (Decidable (_∨_))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem near_check : ∀ g : Pose, ∀ a b : Fin 12,
    let t := tile g (a.val,b.val)
    (∀ p ∈ t, relaxed p) → (∃ p∈t,central p) → ∀ p∈t,pad p := by decide +kernel
private theorem bounds_anchor : ∀g:Pose, |(orient g (1,1)).1|≤2 ∧ |(orient g (1,1)).2|≤2 := by decide +kernel

private theorem central_local {n t} (hn : 6≤n) (ht : t∈placements n) {p : Point}
    (hp : p∈t) (cen : central p) : ∀q∈t,pad q := by
  obtain ⟨sub,g,⟨a,b⟩,rfl⟩ := (mem_placements_iff ..).mp ht
  have relax (v) (hv : v∈tile g (a,b)) : relaxed v := by
    obtain ⟨x,y,_,_,_,_⟩ := (mem_frame_iff ..).mp (sub hv)
    obtain ⟨_,_,_,_,_,eq,thin⟩ := cell_coords (sub hv)
    dsimp [Side] at eq thin
    exact ⟨x,y,by omega⟩
  let anchor := move g (a,b) (1,1)
  have anc := anchor_mem g (a,b)
  have ra := relax _ anc
  have rp := relax p hp
  have phase := (cell_coords (sub hp)).2.2.2.1
  obtain ⟨sa,sb,_⟩ := tile_spans hp anc (Side n)
  obtain ⟨a0,b0⟩ := bounds_anchor g
  rw [abs_le] at a0 b0 sa sb
  dsimp [central,corner,U,V,Phase] at cen
  dsimp [relaxed,U,V,move] at ra rp sa sb
  dsimp [Phase] at phase
  let i : Fin 12 := ⟨a.toNat,by omega⟩
  let j : Fin 12 := ⟨b.toNat,by omega⟩
  have ea : (i.val:ℤ)=a := Int.toNat_of_nonneg (by omega)
  have eb : (j.val:ℤ)=b := Int.toNat_of_nonneg (by omega)
  have h := near_check g i j
  rw [ea,eb] at h
  exact h relax ⟨p,hp,cen⟩

theorem central_neighbors {n t} (hn : 6 ≤ n) (ht : t ∈ placements n)
    {p q : Point} (hp : p ∈ t) (hq : q ∈ t) (i : Fin 3) (hi : Crn n i p) :
    pad (localView (Side n) q i) :=
  central_local hn (read_placement ht i) (mem_image_of_mem _ hp) ((view_central
    (((mem_placements_iff ..).mp ht).1 hp) i).mp hi) _ (mem_image_of_mem _ hq)

def prev (i : Fin 3) : Fin 3 := ⟨(i.val+2)%3,by omega⟩
def next (i : Fin 3) : Fin 3 := ⟨(i.val+1)%3,by omega⟩

theorem view_terminal {n p} (hn : 6≤n) (hp : p∈frame n) (i : Fin 3) :
    terminal (localView (Side n) p i) ↔
      Rgn n (prev i) p ∧ Side n-9 ≤ longitudinal n p (prev i) := by
  obtain ⟨u,v,w,e,f,eq,_⟩ := cell_coords hp
  have big : 18≤Side n := by unfold Side; omega
  have c := cyclic_coords (Side n) p
  have d := cyclic_coords (Side n) (rotate (Side n) p)
  have ee := cyclic_phase hp
  have ff := cyclic_phase (p := rotate (Side n) p) (rotate_mem_frame.mpr hp)
  change _ ↔ region (Side n) (U p) (V p) (W (Side n) p) (Phase p) ⟨(prev i).val,by omega⟩ ∧ _
  fin_cases i <;> simp [prev,terminal,region,straight,longitudinal,localView,c.1,c.2.1,c.2.2,d.1,d.2.1,ee,ff] <;> omega

private theorem prev_next (i : Fin 3) : prev (next i)=i := by fin_cases i <;> decide

theorem boundary_iff {n : ℕ} (hn : 6≤n) {t : Finset Point} (ht : t ∈ placements n) :
    t ∈ boundary n ↔ ∃ i : Fin 3, cornerRule (t.image (fun p => localView (Side n) p i)) := by
  classical
  have sub := ((mem_placements_iff ..).mp ht).1
  have non : t.Nonempty := by obtain ⟨_,g,d,rfl⟩ := (mem_placements_iff ..).mp ht; exact ⟨_,anchor_mem g d⟩
  have middle_iff (i : Fin 3) : t ∈ middle n i ↔
      (∀ p∈t, Rgn n i p) ∧ ∃ p∈t, longitudinal n p i < Side n-9 := by
    rw [middle,mem_filter]
    constructor
    · rintro ⟨_,h,f⟩
      exact ⟨fun p hp => (zone_iff.mp (h hp)).2,f⟩
    · rintro ⟨h,f⟩
      exact ⟨ht, fun p hp => zone_iff.mpr ⟨sub hp,h p hp⟩,f⟩
  have stays : t ∈ middles n ↔ ∃ i, t∈middle n i := by
    simp only [middles,mem_union]
    constructor
    · rintro (h|h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · rintro ⟨i,h⟩
      fin_cases i
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  simp only [boundary,mem_sdiff,ht,true_and,stays]
  constructor
  · intro no
    by_cases cornerHit : ∃ i p, p∈t ∧ Crn n i p
    · obtain ⟨i,p,hp,hi⟩ := cornerHit
      refine ⟨i,?_, Or.inl ⟨_,mem_image_of_mem _ hp,(view_central (sub hp) i).mp hi⟩⟩
      intro v hv
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
      exact central_neighbors hn ht hp hq i hi
    · have allR (p) (hp : p∈t) : ∃ i, Rgn n i p :=
        (as_cases (sub hp) hn).resolve_right (fun ⟨i,hi⟩ => cornerHit ⟨i,p,hp,hi⟩)
      obtain ⟨p,hp⟩ := non
      obtain ⟨i,hi⟩ := allR p hp
      have whole (q) (hq : q∈t) : Rgn n i q := by
        obtain ⟨j,hj⟩ := allR q hq
        rw [same_strip ht hp hq i j hi hj]
        exact hj
      have low (q) (hq : q∈t) : Side n-9 ≤ longitudinal n q i :=
        le_of_not_gt (fun h => no ⟨i,(middle_iff i).mpr ⟨whole,q,hq,h⟩⟩)
      have tail (x) (hx : x∈t.image (fun p => localView (Side n) p (next i))) : terminal x := by
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
        apply (view_terminal hn (sub hq) (next i)).mpr
        rw [prev_next]; exact ⟨whole q hq,low q hq⟩
      exact ⟨next i,fun x hx => Or.inr ⟨(tail x hx).1,by have e := (tail x hx).2.2; omega⟩,Or.inr tail⟩
  · rintro ⟨i,_,hit|tail⟩ ⟨j,hj⟩
    · obtain ⟨x,hx,hc⟩ := hit
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      have hc' := (view_central (sub hp) i).mpr hc
      have hs := ((middle_iff j).mp hj).1 p hp
      obtain ⟨k,_,uniq⟩ := frame_partition hn (sub hp)
      have eq := (uniq _ hc').trans (uniq _ hs).symm
      have z := congrArg (fun k : Fin 6 => k.val) eq
      change 3+i.val=j.val at z
      omega
    · obtain ⟨whole,p,hp,lp⟩ := (middle_iff j).mp hj
      obtain ⟨rp,ge⟩ := (view_terminal hn (sub hp) i).mp (tail _ (mem_image_of_mem _ hp))
      have ij := same_strip ht hp hp _ _ rp (whole p hp)
      rw [ij] at ge; omega

end KnechtGeometry

namespace KnechtGeometry
open Finset KnechtCover OMA.S_oeis_a366704

theorem view_membership (n : ℕ) (i : Fin 3) (t : Finset Point) :
    readTile n i t ∈ placements n ↔ t ∈ placements n := by
  refine ⟨fun h => ?_,fun h => read_placement h i⟩
  simpa only [tile_recover] using read_placement h (opposite i)

theorem padded_frame {n m : ℕ} (hn : 6 ≤ n) (hm : 6 ≤ m) {p : Point} (h : pad p) :
    p∈frame n ↔ p∈frame m := by
  rw [mem_frame_iff,mem_frame_iff]
  dsimp [pad,U,V,Phase] at h
  constructor <;> rintro ⟨a,b,c,d,e,f⟩ <;> refine ⟨a,b,c,d,?_,?_⟩ <;> omega

class FrameReference where
  width : ℕ
  large : 20 ≤ width

variable [refWidth : FrameReference]

noncomputable def catalogue : Finset (Finset Point) := by classical exact (placements refWidth.width).filter cornerRule

set_option maxRecDepth 4000 in
theorem catalogue_iff {n : ℕ} (hn : 6 ≤ n) {t : Finset Point} :
    t∈catalogue ↔ t∈placements n ∧ cornerRule t := by
  classical
  have changeN {i j : ℕ} (hi : 6 ≤ i) (hj : 6 ≤ j) (h : t∈placements i) (rule : cornerRule t) :
      t∈placements j := by
    obtain ⟨sub,pose⟩ := (mem_placements_iff ..).mp h
    exact (mem_placements_iff ..).mpr ⟨fun p hp => (padded_frame hi hj (rule.1 p hp)).mp (sub hp),pose⟩
  simp only [catalogue,mem_filter]
  exact ⟨fun ⟨h,c⟩ => ⟨changeN (i := refWidth.width) (j := n) (by have := refWidth.large; omega) hn h c,c⟩, fun ⟨h,c⟩ => ⟨changeN (i := n) (j := refWidth.width) hn (by have := refWidth.large; omega) h c,c⟩⟩

set_option maxRecDepth 4000 in
theorem boundary_as_charts (n : ℕ) (hn : 6 ≤ n) :
    boundary n = (univ : Finset (Fin 3)).biUnion (fun i => catalogue.image (readTile n (opposite i))) := by
  classical
  ext t
  simp only [mem_biUnion,mem_univ,true_and,mem_image]
  constructor
  · intro h
    have place := (mem_sdiff.mp h).1
    obtain ⟨i,rule⟩ := (boundary_iff hn place).mp h
    exact ⟨i,readTile n i t,(catalogue_iff hn).mpr ⟨read_placement (t := t) place i,rule⟩,tile_recover ..⟩
  · rintro ⟨i,v,hv,rfl⟩
    obtain ⟨place,rule⟩ := (catalogue_iff hn).mp hv
    apply (boundary_iff hn (read_placement (t := v) place (opposite i))).mpr
    refine ⟨i,?_⟩
    change cornerRule (readTile n i (readTile n (opposite i) v))
    have e := tile_recover n (opposite i) v
    rw [opposite_twice] at e
    rwa [e]

end KnechtGeometry


namespace KnechtGeometry
variable [refWidth : FrameReference]
open Finset KnechtCover OMA.S_oeis_a366704

def chartCell (n : ℕ) (i : Fin 3) (p : Point) := localView (Side n) p (opposite i)
def chartTile (n : ℕ) (i : Fin 3) (t : Finset Point) := readTile n (opposite i) t
def chartSet (n : ℕ) (i : Fin 3) (s : Finset (Finset Point)) := s.image (chartTile n i)

theorem read_chart (n : ℕ) (i : Fin 3) (t : Finset Point) :
    readTile n i (chartTile n i t)=t := by
  simpa only [chartTile,opposite_twice] using tile_recover n (opposite i) t

theorem chartCell_inj (n : ℕ) (i : Fin 3) : Function.Injective (chartCell n i) :=
  (viewEquiv n i).symm.injective

theorem chartTile_inj (n : ℕ) (i : Fin 3) : Function.Injective (chartTile n i) :=
  Function.LeftInverse.injective (read_chart n i)

theorem chart_mem_iff {n i p t} : chartCell n i p∈chartTile n i t ↔ p∈t := by
  change chartCell n i p ∈ t.image (chartCell n i) ↔ p∈t
  exact (chartCell_inj n i).mem_finset_image

theorem chart_tile_disjoint (n : ℕ) (i : Fin 3) (s t : Finset Point) :
    Disjoint (chartTile n i s) (chartTile n i t) ↔ Disjoint s t := by
  exact Finset.disjoint_image (chartCell_inj n i)

theorem pads_separate {n : ℕ} (hn : 6 ≤ n) {p : Point} (hp : p∈frame n)
    {i j : Fin 3} (ne : i≠j) (hi : pad (localView (Side n) p i)) (hj : pad (localView (Side n) p j)) : False := by
  obtain ⟨u,v,w,e,f,eq,_⟩ := cell_coords hp
  have big : 18≤Side n := by unfold Side; omega
  have third : (rotate (Side n) (rotate (Side n) p)).2=p.1 := by simp [rotate]
  have e₁ : Phase (rotate (Side n) p)=Phase p := ((mem_frame_iff ..).mp hp).2.2.1.symm
  have e₂ : Phase (rotate (Side n) (rotate (Side n) p))=Phase (rotate (Side n) p) :=
    ((mem_frame_iff ..).mp (show rotate (Side n) p ∈ frame n from rotate_mem_frame.mpr hp)).2.2.1.symm
  have a : U (rotate (Side n) p)=V p := rfl
  have b : V (rotate (Side n) p)=W (Side n) p := rfl
  have c : U (rotate (Side n) (rotate (Side n) p))=W (Side n) p := rfl
  have d : V (rotate (Side n) (rotate (Side n) p))=U p := by unfold V U; rw [third]
  fin_cases i <;> fin_cases j <;> first
    | exact ne rfl
    | (simp [localView,pad,a,b,c,d,e₁,e₂] at hi hj; omega)


theorem cross_disjoint {n : ℕ} (hn : 6 ≤ n) {i j : Fin 3} (ne : i≠j)
    {s t : Finset Point} (hs : s∈catalogue) (ht : t∈catalogue) :
    Disjoint (chartTile n i s) (chartTile n j t) := by
  apply Finset.disjoint_left.mpr
  intro p hi hj
  have gs := (catalogue_iff hn).mp hs
  have gt := (catalogue_iff hn).mp ht
  have state := read_placement gs.1 (opposite i)
  have pframe := ((mem_placements_iff ..).mp state).1 hi
  apply pads_separate hn pframe ne
  · apply gs.2.1
    rw [←read_chart n i s]
    exact mem_image_of_mem _ hi
  · apply gt.2.1
    rw [←read_chart n j t]
    exact mem_image_of_mem _ hj

end KnechtGeometry


namespace KnechtGeometry
variable [refWidth : FrameReference]
open Finset KnechtCover OMA.S_oeis_a366704

noncomputable def cornerOptions := partials catalogue (frame refWidth.width)
abbrev OptionChoice := ↥cornerOptions
abbrev Configuration := Fin 3 → OptionChoice
def assembled (n : ℕ) (s : Configuration) : Finset (Finset Point) :=
  Finset.univ.biUnion (fun i => chartSet n i (s i).val)

theorem assembled_iff {n s t} : t∈assembled n s ↔ ∃ i v, v∈(s i).val ∧ chartTile n i v=t := by
  simp [assembled,chartSet]

private theorem option_sub (c : OptionChoice) : c.val ⊆ catalogue :=
  (mem_partials.mp c.property).1

theorem chart_eq {n : ℕ} (hn : 6 ≤ n) {i j : Fin 3} {s t : Finset Point}
    (hs : s∈catalogue) (ht : t∈catalogue) (eq : chartTile n i s=chartTile n j t) : i=j ∧ s=t := by
  have ij : i=j := by
    by_contra ne
    have dis := cross_disjoint hn ne hs ht
    obtain ⟨_,g,d,gs⟩ := (mem_placements_iff n s).mp ((catalogue_iff hn).mp hs).1
    have pt : move g d (1,1) ∈ s := gs ▸ anchor_mem g d
    have mem := (chart_mem_iff (n:=n) (i:=i)).mpr pt
    exact Finset.disjoint_left.mp dis mem (eq ▸ mem)
  subst j
  exact ⟨rfl,chartTile_inj n i eq⟩

theorem chart_in_assembled {n : ℕ} (hn : 6 ≤ n) (s : Configuration) {i : Fin 3}
    {t : Finset Point} (ht : t∈catalogue) : chartTile n i t∈assembled n s ↔ t∈(s i).val := by
  constructor
  · rintro h
    obtain ⟨j,v,hv,eq⟩ := assembled_iff.mp h
    obtain ⟨rfl,rfl⟩ := chart_eq hn (option_sub _ hv) ht eq
    exact hv
  · exact fun h => assembled_iff.mpr ⟨i,t,h,rfl⟩

theorem assembly_valid (n : ℕ) (hn : 6 ≤ n) (s : Configuration) :
    assembled n s ∈ partials (boundary n) (frame n) := by
  apply mem_partials.mpr
  have sub : assembled n s ⊆ boundary n := by
    intro t ht
    obtain ⟨i,v,hv,rfl⟩ := assembled_iff.mp ht
    rw [boundary_as_charts n hn]
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (option_sub _ hv)⟩
  refine ⟨sub,?_,?_⟩
  · intro p hp
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp hp
    exact ((mem_placements_iff ..).mp (mem_sdiff.mp (sub ht)).1).1 pt
  · intro a ha b hb ne
    obtain ⟨i,v,hv,rfl⟩ := assembled_iff.mp ha
    obtain ⟨j,w,hw,rfl⟩ := assembled_iff.mp hb
    by_cases e : i=j
    · subst j
      apply (chart_tile_disjoint n i v w).mpr
      exact (mem_partials.mp (s i).property).2.2 _ hv _ hw (fun h => ne (h ▸ rfl))
    · exact cross_disjoint hn e (option_sub _ hv) (option_sub _ hw)

noncomputable def extract (n : ℕ) (s : Finset (Finset Point)) (i : Fin 3) :=
  catalogue.filter (fun t => chartTile n i t ∈ s)

theorem extract_valid {n : ℕ} (s : Finset (Finset Point)) (hs : s∈partials (boundary n) (frame n))
    (i : Fin 3) : extract n s i∈cornerOptions := by
  apply mem_partials.mpr
  refine ⟨filter_subset ..,?_,?_⟩
  · intro p hp
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp hp
    exact ((mem_placements_iff refWidth.width t).mp ((catalogue_iff (n:=refWidth.width) (by have := refWidth.large; omega)).mp (mem_filter.mp ht).1).1).1 pt
  · intro a ha b hb ne
    apply (chart_tile_disjoint n i a b).mp
    exact (mem_partials.mp hs).2.2 _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2 ((chartTile_inj n i).ne ne)

noncomputable def choicesEquiv (n : ℕ) (hn : 6 ≤ n) :
    Configuration ≃ ↥(partials (boundary n) (frame n)) where
  toFun s := ⟨assembled n s,assembly_valid n hn s⟩
  invFun s i := ⟨extract n s.val i,extract_valid _ s.property i⟩
  left_inv s := by
    funext i
    apply Subtype.ext
    ext t
    change (t ∈ extract n (assembled n s) i) ↔ t ∈ (s i).val
    rw [extract,mem_filter]
    exact ⟨fun ⟨ht,h⟩ => (chart_in_assembled hn s ht).mp h,fun h =>
      ⟨option_sub _ h,(chart_in_assembled hn s (option_sub _ h)).mpr h⟩⟩
  right_inv s := by
    apply Subtype.ext
    ext t
    rw [show t∈(⟨assembled n (fun i => ⟨extract n s.val i,extract_valid _ s.property i⟩),_⟩ :
      ↥(partials (boundary n) (frame n))).val ↔ _ from assembled_iff]
    constructor
    · rintro ⟨i,v,hv,rfl⟩
      exact (mem_filter.mp hv).2
    · intro ht
      have hb := (mem_partials.mp s.property).1 ht
      rw [boundary_as_charts n hn] at hb
      obtain ⟨i,_,v,hv,rfl⟩ := by simpa only [mem_biUnion,mem_image] using hb
      exact ⟨i,v,mem_filter.mpr ⟨hv,ht⟩,rfl⟩

end KnechtGeometry

namespace KnechtGeometry
variable [refWidth : FrameReference]
open OMA.S_oeis_a366704 KnechtCover Finset

def completeCorners (s : Configuration) : Prop := ∀ i : Fin 3, ∀ p ∈ frame refWidth.width,
  central p → p ∈ (s i).val.biUnion id

theorem central_pad {p : Point} (h : central p) : pad p := by
  unfold central corner at h
  unfold pad
  omega

theorem ink_iff {n : ℕ} (hn : 6 ≤ n) (s : Configuration) (i : Fin 3) {p : Point}
    (hp : p∈frame n) (hpad : pad (localView (Side n) p i)) :
    p ∈ (assembled n s).biUnion id ↔ localView (Side n) p i ∈ (s i).val.biUnion id := by
  have inv : chartCell n i (localView (Side n) p i)=p := reverse_view ..
  constructor
  · intro h
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp h
    obtain ⟨j,v,hv,rfl⟩ := assembled_iff.mp ht
    have p' : localView (Side n) p j ∈ v := by
      rw [←read_chart n j v]
      exact mem_image_of_mem _ pt
    have pad' := ((catalogue_iff hn).mp ((mem_partials.mp (s j).property).1 hv)).2.1 _ p'
    have same : i=j := by by_contra ne; exact pads_separate hn hp ne hpad pad'
    subst j
    exact mem_biUnion.mpr ⟨v,hv,p'⟩
  · intro h
    obtain ⟨v,hv,pt⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨chartTile n i v,assembled_iff.mpr ⟨i,v,hv,rfl⟩,inv ▸ (chart_mem_iff.mpr pt)⟩

private theorem in_zones {n p} (hf : p∈frame n) : p∈zones n ↔ ∃ i, Rgn n i p := by
  simp only [zones,mem_union,zone_iff,hf,true_and]
  constructor
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨i,h⟩
    fin_cases i
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

private theorem off_zones {n p} (hn : 6 ≤ n) (hp : p∈frame n) :
    p∉zones n ↔ ∃ i, Crn n i p := by
  rw [in_zones hp]
  obtain ⟨k,hk,uniq⟩ := frame_partition hn hp
  constructor
  · intro none
    fin_cases k
    · exact (none ⟨0,hk⟩).elim
    · exact (none ⟨1,hk⟩).elim
    · exact (none ⟨2,hk⟩).elim
    · exact ⟨0,hk⟩
    · exact ⟨1,hk⟩
    · exact ⟨2,hk⟩
  · rintro ⟨i,hi⟩ ⟨j,hj⟩
    have eq := congrArg (fun k : Fin 6 => k.val) ((uniq _ hi).trans (uniq _ hj).symm)
    change 3+i.val=j.val at eq
    omega

theorem fixed_guard {n : ℕ} (hn : 6 ≤ n) (s : Configuration) :
    (frame n \ (assembled n s).biUnion id ⊆ zones n) ↔ completeCorners s := by
  classical
  constructor
  · intro sub i p hp centralp
    let q := chartCell n i p
    have eq : localView (Side n) q i=p := (viewEquiv n i).apply_symm_apply _
    have pq : p∈frame n := (padded_frame (show 6≤refWidth.width by have := refWidth.large; omega) hn (central_pad centralp)).mp hp
    have qf : q∈frame n := view_frame (opposite i) pq
    have c : central (localView (Side n) q i) := eq.symm ▸ centralp
    have off := (off_zones hn qf).mpr ⟨i,(view_central qf i).mpr c⟩
    have ink : q∈(assembled n s).biUnion id := by
      by_contra h
      exact off (sub (mem_sdiff.mpr ⟨qf,h⟩))
    exact eq ▸ ((ink_iff hn s i qf (central_pad c)).mp ink)
  · intro fixed p hp
    obtain ⟨hf,no⟩ := mem_sdiff.mp hp
    by_contra outside
    obtain ⟨i,ci⟩ := (off_zones hn hf).mp outside
    have c := (view_central hf i).mp ci
    have pad' := central_pad c
    have ref := (padded_frame hn (show 6≤refWidth.width by have := refWidth.large; omega) pad').mp (view_frame i hf)
    exact no ((ink_iff hn s i hf pad').mpr (fixed i _ ref c))

noncomputable def residual (n : ℕ) (s : Configuration) := frame n \ (assembled n s).biUnion id
noncomputable def factor (n : ℕ) (s : Configuration) (i : Fin 3) :=
  (family (middle n i) (residual n s ∩ zone n i)).card

open scoped Classical in
theorem fixed_cut (n : ℕ) (hn : 6 ≤ n) : a n =
    ∑ s : Configuration, if completeCorners s then factor n s 0 * (factor n s 1 * factor n s 2) else 0 := by
  classical
  let F (u : Finset (Finset Point)) :=
    let R := frame n \ u.biUnion id
    if R⊆zones n then (family (middle n 0) (R∩zone n 0)).card *
      ((family (middle n 1) (R∩zone n 1)).card*(family (middle n 2) (R∩zone n 2)).card) else 0
  rw [cut_frame n hn]
  change (∑ u ∈ partials (boundary n) (frame n), F u)=_
  rw [←Finset.sum_attach]
  change (∑ u : ↥(partials (boundary n) (frame n)), F u.val)=_
  rw [←(choicesEquiv n hn).sum_comp (fun u => F u.val)]
  apply sum_congr rfl
  intro s _
  change F (assembled n s)=_
  simp only [F,fixed_guard hn,factor,residual]

end KnechtGeometry

namespace KnechtSphinx
def occ : List ℕ → ℕ
  | [] => 0
  | a::as => a ||| occ as

def line (a : ℕ) := 256*a
def flat : List (List ℕ) → List ℕ
  | [] => []
  | g::gs => g ++ (flat gs).map line

def desired : ℕ → ℕ → ℕ
  | 0,t => t
  | k+1,t => 255 + line (desired k t)

private theorem fold_occ (l : List ℕ) (s : ℕ) : l.foldl (· ||| ·) s = s ||| occ l := by
  induction l generalizing s with
  | nil => simp [occ]
  | cons a as ih => rw [List.foldl_cons,ih,occ,Nat.or_assoc]

private theorem div_or (a b : ℕ) : (a ||| b)/256=a/256 ||| b/256 :=
  Nat.or_div_two_pow (n:=8)
private theorem mod_or (a b : ℕ) : (a ||| b)%256=a%256 ||| b%256 :=
  Nat.or_mod_two_pow (n:=8)
private theorem div_and (a b : ℕ) : (a &&& b)/256=a/256 &&& b/256 :=
  Nat.and_div_two_pow (n:=8)
private theorem mod_and (a b : ℕ) : (a &&& b)%256=a%256 &&& b%256 :=
  Nat.and_mod_two_pow (n:=8)

private theorem line_div (b : ℕ) : line b / 256=b := by simp [line]
private theorem line_mod (b : ℕ) : line b % 256=0 := by simp [line]

private theorem dis_lift (a b : ℕ) : a &&& line b=0 ↔ a/256 &&& b=0 := by
  have ad := div_and a (line b)
  have am := mod_and a (line b)
  simp only [line_div,line_mod,Nat.and_zero] at ad am
  omega

private theorem occ_append (a b : List ℕ) : occ (a++b)=occ a ||| occ b := by
  induction a with
  | nil => simp [occ]
  | cons x xs ih => simp [occ,ih,Nat.or_assoc]

private theorem occ_map (a : List ℕ) : occ (a.map line)=line (occ a) := by
  have hh (a b : ℕ) : line (a ||| b) = line a ||| line b := by
    simpa only [line,Nat.shiftLeft_eq,Nat.mul_comm,show 2^8=256 by decide] using
      (Nat.shiftLeft_or_distrib (a:=a) (b:=b) (i:=8))
  induction a with
  | nil => simp [occ,line]
  | cons x xs ih => simp only [List.map_cons,occ,ih,hh]

private theorem free_occ (s b : ℕ) (g : List ℕ) :
    (s ||| occ g) &&& b=0 ↔ s &&& b=0 ∧ ∀ a∈g, a &&& b=0 := by
  induction g generalizing s with
  | nil => simp [occ]
  | cons a as ih => rw [occ,←Nat.or_assoc,ih,Nat.and_or_distrib_right,Nat.or_eq_zero_iff]; simp [and_assoc]

private theorem cover_step (a b c : ℕ) :
    a ||| line b=255+line c ↔ a%256=255 ∧ a/256 ||| b=c := by
  have ad := div_or a (line b)
  have am := mod_or a (line b)
  simp [line] at ad am ⊢
  omega

def packed (k s t : ℕ) (xs : List (List ℕ)) : Prop :=
  xs.length=k ∧ (∀ g∈xs, g.Sublist compactTiles) ∧
  (flat xs).Pairwise (fun a b => a &&& b=0) ∧ (∀ a∈flat xs, s &&& a=0) ∧
  (s ||| occ (flat xs)) = desired k t

theorem routes_iff_packed (k s t : ℕ) (xs : List (List ℕ)) :
    xs ∈ routes k s t ↔ packed k s t xs := by
  induction k generalizing s xs with
  | zero =>
    cases xs with
    | nil => by_cases h : s=t <;> simp [routes,packed,flat,occ,desired,h]
    | cons g gs => by_cases h : s=t <;> simp [routes,packed,h]
  | succ k ih =>
    cases xs with
    | nil => simp [packed,routes]
    | cons g gs =>
      rw [routes_cons]
      simp only [exit_iff,fold_occ,ih,packed,List.length_cons,Nat.succ.injEq,
        List.forall_mem_cons,flat,List.pairwise_append,List.pairwise_map,List.forall_mem_append,
        List.forall_mem_map,occ_append,occ_map,←Nat.or_assoc,desired,cover_step]
      simp only [dis_lift,line_div]
      constructor
      · rintro ⟨u,⟨sub,pair,free,full,rfl⟩,len,subs,ps,freeS,covered⟩
        have h := fun b hb => (free_occ s (line b) g).mp ((dis_lift ..).mpr (freeS b hb))
        exact ⟨len,⟨sub,subs⟩,⟨pair,ps,fun a ha b hb => (dis_lift ..).mp ((h b hb).2 a ha)⟩,
          ⟨free,fun b hb => (dis_lift ..).mp (h b hb).1⟩,full,covered⟩
      · rintro ⟨len,⟨sub,subs⟩,⟨pair,ps,mix⟩,⟨free,fr⟩,full,covered⟩
        refine ⟨_,⟨sub,pair,free,full,rfl⟩,len,subs,ps,?_,covered⟩
        intro b hb
        apply (dis_lift ..).mp
        exact (free_occ s (line b) g).mpr ⟨(dis_lift ..).mpr (fr b hb),fun a ha => (dis_lift ..).mpr (mix a ha b hb)⟩

end KnechtSphinx

namespace KnechtSphinx
open Finset

def codes : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 => compactTiles.toFinset ∪ (codes k).image line
def wellRows (k : ℕ) (xs : List (List ℕ)) := xs.length=k ∧ ∀ g∈xs, g.Sublist compactTiles

set_option maxRecDepth 2000 in
theorem touches_col : ∀ a∈compactTiles, a%256≠0 := by decide +kernel
theorem opts_nodup : compactTiles.Nodup := by decide +kernel
theorem line_inj : Function.Injective line := by intro x y h; unfold line at h; omega
theorem base_ne_line {a : ℕ} (ha : a∈compactTiles) (b : ℕ) : a≠line b := by
  intro eq
  exact touches_col a ha (by simp [eq,line])

def unfoldRows : ℕ → Finset ℕ → List (List ℕ)
  | 0,_ => []
  | k+1,S => compactTiles.filter (fun a=>a∈S) :: unfoldRows k ((codes k).filter (fun b=>line b∈S))

theorem unfold_well (k : ℕ) (S : Finset ℕ) : wellRows k (unfoldRows k S) := by
  induction k generalizing S with
  | zero => simp [wellRows,unfoldRows]
  | succ k ih =>
    obtain ⟨len,sub⟩ := ih ((codes k).filter (fun b=>line b∈S))
    exact ⟨by simp [unfoldRows,len],List.forall_mem_cons.mpr ⟨List.filter_sublist,sub⟩⟩

theorem unfold_flat (k : ℕ) {S : Finset ℕ} (hs : S⊆codes k) : (flat (unfoldRows k S)).toFinset=S := by
  induction k generalizing S with
  | zero => exact (Finset.subset_empty.mp hs).symm
  | succ k ih =>
    have eq := ih (Finset.filter_subset (fun b=>line b∈S) (codes k))
    ext a
    simp only [unfoldRows,flat,List.mem_toFinset,List.mem_append,List.mem_filter,decide_eq_true_eq,List.mem_map]
    constructor
    · rintro (⟨_,h⟩|⟨b,hb,rfl⟩)
      · exact h
      · exact (mem_filter.mp (show b∈(codes k).filter (fun q=>line q∈S) from eq ▸ List.mem_toFinset.mpr hb)).2
    · intro ha
      rcases mem_union.mp (hs ha) with ho|hi
      · exact Or.inl ⟨List.mem_toFinset.mp ho,ha⟩
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
        exact Or.inr ⟨b,List.mem_toFinset.mp (eq.symm ▸ mem_filter.mpr ⟨hb,ha⟩),rfl⟩

private theorem filter_sublist_mem {α : Type*} [DecidableEq α] {s l : List α}
    (h : s.Sublist l) (nl : l.Nodup) (P : α → Bool) (iff : ∀ a∈l, P a = true ↔ a∈s) :
    l.filter P=s := by
  induction h with
  | slnil => rfl
  | @cons s l a h ih =>
    have ns := List.nodup_cons.mp nl
    have ha : P a=false := by
      apply Bool.eq_false_iff.mpr
      exact fun q => ns.1 (h.subset ((iff a List.mem_cons_self).mp q))
    simp only [List.filter_cons,ha,Bool.false_eq_true,↓reduceIte]
    exact ih ns.2 (fun b hb => iff b (List.mem_cons_of_mem _ hb))
  | @cons_cons s l a h ih =>
    have ns := List.nodup_cons.mp nl
    have ha := (iff a List.mem_cons_self).mpr List.mem_cons_self
    simp only [List.filter_cons,ha,↓reduceIte,List.cons.injEq,true_and]
    apply ih ns.2
    intro b hb
    have ne : b≠a := by rintro rfl; exact ns.1 hb
    simpa [ne] using iff b (List.mem_cons_of_mem _ hb)

theorem class_flat {k xs} (h : wellRows k xs) : (flat xs).toFinset⊆codes k ∧
    (flat xs).Nodup ∧ unfoldRows k (flat xs).toFinset=xs := by
  induction xs generalizing k with
  | nil =>
    obtain ⟨rfl,_⟩ := h
    simp [flat,codes,unfoldRows]
  | cons g gs ih =>
    obtain ⟨rfl,sub⟩ := h
    obtain ⟨gsub,gssub⟩ := List.forall_mem_cons.mp sub
    obtain ⟨sc,nc,dc⟩ := ih (k:=gs.length) ⟨rfl,gssub⟩
    have none (a) (ha : a∈compactTiles) (b) : a≠line b := base_ne_line ha b
    have raw (a) (ha : a∈compactTiles) : a∈(flat (g::gs)).toFinset ↔ a∈g := by
      simp only [flat,List.mem_toFinset,List.mem_append,List.mem_map]
      exact ⟨fun x => x.resolve_right (fun ⟨b,_,eq⟩ => none a ha b eq.symm),Or.inl⟩
    have rest (a) : line a∈(flat (g::gs)).toFinset ↔ a∈flat gs := by
      simp only [flat,List.mem_toFinset,List.mem_append,List.mem_map]
      refine ⟨?_,fun h => Or.inr ⟨a,h,rfl⟩⟩
      rintro (h|⟨b,hb,eq⟩)
      · exact (none _ (gsub.subset h) a rfl).elim
      · exact line_inj eq ▸ hb
    refine ⟨?_,?_,?_⟩
    · intro a ha
      rcases List.mem_append.mp (List.mem_toFinset.mp ha) with h|h
      · exact mem_union_left _ (List.mem_toFinset.mpr (gsub.subset h))
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
        exact mem_union_right _ (mem_image_of_mem _ (sc (List.mem_toFinset.mpr hb)))
    · rw [flat,List.nodup_append]
      refine ⟨gsub.nodup opts_nodup,nc.map line_inj,?_⟩
      intro a ha b hb eq
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
      exact none a (gsub.subset ha) v eq
    · have b : (codes gs.length).filter (fun q=>line q∈(flat (g::gs)).toFinset)=(flat gs).toFinset := by
        ext q
        simp only [mem_filter,rest,List.mem_toFinset]
        exact ⟨And.right,fun h => ⟨sc (List.mem_toFinset.mpr h),h⟩⟩
      change _ :: unfoldRows gs.length _ = g::gs
      congr 1
      · exact filter_sublist_mem gsub opts_nodup _ (fun a ha => by simp only [decide_eq_true_eq]; exact raw a ha)
      · rwa [b]

end KnechtSphinx

namespace KnechtSphinx
open SphinxSeed KnechtCover Finset

theorem support_or (x y : ℕ) : support (x ||| y)=support x ∪ support y := by
  ext i
  simp [Nat.testBit_or]

theorem support_and (x y : ℕ) : support (x &&& y)=support x ∩ support y := by
  ext i
  simp [Nat.testBit_and]

theorem physically_disjoint (x y : ℕ) : x &&& y=0 ↔ Disjoint (support x) (support y) := by
  rw [←support_inj.eq_iff,support_and,Finset.disjoint_iff_inter_eq_empty]
  have z : support 0=∅ := by ext i; simp
  rw [z]

theorem support_occ (xs : List ℕ) : support (occ xs)=xs.toFinset.biUnion support := by
  induction xs with
  | nil => ext i; simp [occ]
  | cons x xs ih => simp [occ,support_or,ih]

theorem list_disjoint {xs : List ℕ} (hn : xs.Nodup) :
    xs.Pairwise (fun x y => x &&& y=0) ↔
    ∀ x∈xs, ∀ y∈xs, x≠y → Disjoint (support x) (support y) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons,ih (List.nodup_cons.mp hn).2]
    constructor
    · rintro ⟨h,hh⟩ x hx y hy ne
      rcases List.mem_cons.mp hx with rfl|xs <;> rcases List.mem_cons.mp hy with rfl|ys
      · exact (ne rfl).elim
      · exact (physically_disjoint ..).mp (h y ys)
      · exact ((physically_disjoint ..).mp (h x xs)).symm
      · exact hh x xs y ys ne
    · intro ed
      refine ⟨fun y hy => (physically_disjoint ..).mpr (ed _ List.mem_cons_self y (List.mem_cons_of_mem _ hy) ?_),
        fun x hx y hy => ed x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
      rintro rfl
      exact (List.nodup_cons.mp hn).1 hy

def targetCells (k s t : ℕ) := support (desired k t) \ support s

theorem route_family {k s t : ℕ} (fits : support s⊆support (desired k t)) {xs : List (List ℕ)}
    (h : wellRows k xs) :
    xs∈routes k s t ↔ (flat xs).toFinset.image support ∈ family ((codes k).image support) (targetCells k s t) := by
  have facts := class_flat h
  have pool := Finset.image_mono support facts.1
  have nodup := facts.2.1
  have dis {P : Finset ℕ} :
      (∀ x∈P, ∀ y∈P, x≠y → Disjoint (support x) (support y)) ↔
      ∀ x∈P.image support, ∀ y∈P.image support, x≠y → Disjoint x y := by
    constructor
    · rintro hh a ha b hb ne
      obtain ⟨x,xa,rfl⟩ := mem_image.mp ha
      obtain ⟨y,yb,rfl⟩ := mem_image.mp hb
      exact hh x xa y yb (fun h => ne (h ▸ rfl))
    · intro hh x hx y hy ne
      exact hh _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) (support_inj.ne ne)
  have bi : ((flat xs).toFinset.image support).biUnion id = support (occ (flat xs)) := by
    ext i; simp [support_occ,mem_biUnion]
  rw [routes_iff_packed,packed,mem_family,bi,list_disjoint nodup,←dis]
  simp only [List.mem_toFinset,h.1,pool,true_and]
  constructor
  · rintro ⟨_,dj,fr,paint⟩
    refine ⟨?_,dj⟩
    have union := congrArg support paint
    rw [support_or] at union
    ext i
    rw [targetCells,mem_sdiff,←union,mem_union]
    constructor
    · intro hi
      refine ⟨Or.inr hi,?_⟩
      rw [support_occ] at hi
      obtain ⟨a,ha,ia⟩ := mem_biUnion.mp hi
      exact fun ins => Finset.disjoint_left.mp ((physically_disjoint ..).mp (fr _ (List.mem_toFinset.mp ha))) ins ia
    · exact fun h => h.1.resolve_left h.2
  · rintro ⟨area,dj⟩
    refine ⟨h.2,dj,?_,?_⟩
    · intro a ha
      apply (physically_disjoint ..).mpr
      apply Finset.disjoint_left.mpr
      intro i ins ina
      have ink : i∈support (occ (flat xs)) := by rw [support_occ]; exact mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr ha,ina⟩
      exact (mem_sdiff.mp (area ▸ ink)).2 ins
    · apply support_inj
      rw [support_or,area,targetCells,union_sdiff_of_subset fits]


theorem routes_count (k s t : ℕ) (fit : support s ⊆ support (desired k t)) :
    (routes k s t).card=(family ((codes k).image support) (targetCells k s t)).card := by
  have valid (xs) (hx : xs∈routes k s t) : wellRows k xs :=
    ⟨((routes_iff_packed ..).mp hx).1,((routes_iff_packed ..).mp hx).2.1⟩
  apply Finset.card_bij (fun xs _ => (flat xs).toFinset.image support)
  · intro xs hx
    exact (route_family fit (valid _ hx)).mp hx
  · intro xs hx ys hy eq
    have eq' := Finset.image_injective support_inj eq
    have same := congrArg (unfoldRows k) eq'
    simpa only [(class_flat (valid _ hx)).2.2,(class_flat (valid _ hy)).2.2] using same
  · intro cover hc
    let S := (codes k).filter (fun a => support a∈cover)
    have sub : S⊆codes k := filter_subset ..
    have img : S.image support = cover := by
      ext a
      constructor
      · intro h
        obtain ⟨b,hb,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hb).2
      · intro h
        obtain ⟨b,hb,rfl⟩ := mem_image.mp ((mem_family.mp hc).1 h)
        exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,h⟩,rfl⟩
    refine ⟨unfoldRows k S,?_,?_⟩
    · apply (route_family fit (unfold_well ..)).mpr
      rwa [unfold_flat k sub,img]
    · rw [unfold_flat k sub,img]

theorem physical_covers (k : ℕ) (s t : State) (fit : support (mask s) ⊆ support (desired k (mask t))) :
    ((family ((codes k).image support) (targetCells k (mask s) (mask t))).card : ℤ) =
    physicalWalk k (mask s) (mask t) := by
  rw [←routes_count k _ _ fit,route_walk]

end KnechtSphinx

namespace KnechtGeometry
open OMA.S_oeis_a366704 KnechtCover KnechtSphinx SphinxSeed Finset

def shiftP (d : ℤ) (p : Point) : Point := (p.1+3*d,p.2)
def shiftT (d : ℤ) (t : Finset Point) := t.image (shiftP d)
def rawCell (i : ℕ) : Point :=
  (3*((i/8:ℕ):ℤ)+((i:ℤ)%2+1),3*(((i:ℤ)%8)/2)+((i:ℤ)%2+1))
def unpack (m : ℕ) := (support m).image rawCell
def stock := compactTiles.toFinset.image unpack

theorem rawCell_inj : Function.Injective rawCell := by
  intro a b eq
  have ex := congrArg Prod.fst eq
  have ey := congrArg Prod.snd eq
  dsimp [rawCell] at ex ey
  omega

theorem shift_combine (d f : ℤ) (t : Finset Point) : shiftT d (shiftT f t)=shiftT (d+f) t := by
  simp only [shiftT,image_image]
  apply image_congr; intro p _; apply Prod.ext <;> dsimp [shiftP]; ring

theorem shift_zero (t : Finset Point) : shiftT 0 t=t := by
  have h : shiftP 0 = id := by funext p; simp [shiftP]
  simp [shiftT,h]
theorem shift_inj (d : ℤ) : Function.Injective (shiftP d) := by rintro ⟨a,b⟩ ⟨c,f⟩ e; simpa [shiftP] using e

theorem shift_pose (d : ℤ) (g : Pose) (b : Point) :
    shiftT d (tile g b)=tile g (b.1+d,b.2) := by
  simp only [tile,shiftT,image_image]
  apply image_congr; intro p _; apply Prod.ext <;> dsimp [move,shiftP]; ring

def baseSize (t : Finset Point) : Prop :=
  (∀ p∈t, 0≤p.1 ∧ p.1<9 ∧ 0≤p.2 ∧ p.2<12) ∧ ∃ p∈t, p.1<3
instance (t : Finset Point) : Decidable (baseSize t) := inferInstanceAs (Decidable (_∧_))

private theorem anchor_small : ∀ g : Pose, |(orient g (1,1)).1|≤2 ∧ |(orient g (1,1)).2|≤2 := by decide +kernel

set_option maxRecDepth 3000 in
private theorem stock_table :
    (∀ g : Pose, ∀ i : Fin 4, ∀ j : Fin 5, baseSize (tile g (i.val,j.val)) → tile g (i.val,j.val)∈stock) ∧
    (∀ t∈stock, baseSize t ∧ ∃ g : Pose, ∃ i : Fin 4, ∃ j : Fin 5, t=tile g (i.val,j.val)) := by decide +kernel

theorem stock_spec (t : Finset Point) : t∈stock ↔ baseSize t ∧ ∃ g d, t=tile g d := by
  constructor
  · intro ht
    obtain ⟨size,g,i,j,eq⟩ := stock_table.2 t ht
    exact ⟨size,g,_,eq⟩
  · rintro ⟨size,g,⟨x,y⟩,rfl⟩
    obtain ⟨a,b,c,d⟩ := size.1 _ (anchor_mem g (x,y))
    obtain ⟨hx,hy⟩ := anchor_small g
    dsimp [move] at a b c d
    rw [abs_le] at hx hy
    let i : Fin 4 := ⟨x.toNat,by omega⟩
    let j : Fin 5 := ⟨y.toNat,by omega⟩
    have ix : (i.val:ℤ)=x := Int.toNat_of_nonneg (by omega)
    have jy : (j.val:ℤ)=y := Int.toNat_of_nonneg (by omega)
    rw [←ix,←jy] at size ⊢
    exact stock_table.1 g i j size

theorem support_line (m : ℕ) : support (line m) = (support m).image (·+8) := by
  ext i
  simp only [mem_support,mem_image]
  change (2^8*m).testBit i = true ↔ _
  rw [Nat.testBit_two_pow_mul]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨le,h⟩
    exact ⟨i-8,h,by omega⟩
  · rintro ⟨a,h,rfl⟩
    exact ⟨by omega,by simpa using h⟩

theorem unpack_line (m : ℕ) : unpack (line m)=shiftT 1 (unpack m) := by
  simp only [unpack,support_line,shiftT,image_image]
  apply image_congr
  intro i _
  apply Prod.ext <;> dsimp [rawCell,shiftP] <;> omega

theorem codes_catalog (k : ℕ) : (codes k).image unpack =
    (range k).biUnion (fun c => stock.image (shiftT (c:ℤ))) := by
  ext t
  induction k generalizing t with
  | zero => simp [codes]
  | succ k ih =>
    have step : (codes (k+1)).image unpack = stock ∪ ((codes k).image unpack).image (shiftT 1) := by
      simp only [codes,image_union,image_image,stock]
      apply congrArg _
      apply image_congr; intro x _; exact unpack_line x
    rw [step,mem_union]
    simp only [mem_image,mem_biUnion,mem_range]
    constructor
    · rintro (hs|⟨v,hv,rfl⟩)
      · exact ⟨0,by omega,t,hs,by simp [shift_zero]⟩
      · obtain ⟨c,hc,s,hs,rfl⟩ := by simpa only [mem_biUnion,mem_range,mem_image] using (ih v).mp (mem_image.mpr hv)
        exact ⟨c+1,by omega,s,hs,by rw [shift_combine]; simp [add_comm]⟩
    · rintro ⟨_|c,hc,s,hs,rfl⟩
      · exact Or.inl (by simpa [shift_zero] using hs)
      · refine Or.inr ⟨shiftT (c:ℤ) s,mem_image.mp ((ih _).mpr (mem_biUnion.mpr ⟨c,mem_range.mpr (by omega),mem_image_of_mem _ hs⟩)),?_⟩
        rw [shift_combine]; simp [add_comm]

end KnechtGeometry

namespace KnechtGeometry
open KnechtSphinx KnechtCover SphinxSeed OMA.S_oeis_a366704 Finset

theorem rectangle (n : ℕ) (p : Point) : p∈zone n 0 ↔
     0 ≤ p.2 ∧ p.2<12 ∧ 21≤p.1 ∧ p.1<3*((n:ℤ)+5) ∧ p.1%3=p.2%3 ∧ p.1%3≠0 := by
  rw [zone_iff,mem_frame_iff]
  change _ ∧ straight (Side n) (U p) (V p) ↔ _
  dsimp [straight,Side,U,V]
  omega

private theorem valid_phase : ∀ g : Pose, ∀ p∈sphinx,
    (orient g p).1%3=(orient g p).2%3 ∧ (orient g p).1%3≠0 := by decide +kernel

theorem tile_phase {g d p} (hp : p∈tile g d) : p.1%3=p.2%3 ∧ p.1%3≠0 := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  obtain ⟨a,b⟩ := valid_phase g q hq
  dsimp [move]; omega

theorem middle_stock (n : ℕ) (hn : 6 ≤ n) : middle n 0 =
    (range (n-4)).biUnion (fun c => stock.image (shiftT ((c:ℤ)+7))) := by
  classical
  ext t
  simp only [mem_biUnion,mem_range,mem_image]
  constructor
  · intro ht
    obtain ⟨place,sub,p,hp,low⟩ := mem_filter.mp ht
    obtain ⟨_,g,d,rfl⟩ := (mem_placements_iff ..).mp place
    let cols := (tile g d).image U
    have ex : cols.Nonempty := ⟨U p,mem_image_of_mem _ hp⟩
    let m := cols.min' ex
    have mem : m∈cols := min'_mem .. 
    obtain ⟨q,hq,eq⟩ := mem_image.mp mem
    have lt (v) (hv : v∈tile g d) : m≤U v := min'_le _ _ (mem_image_of_mem U hv)
    have qcoord := (rectangle ..).mp (sub hq)
    have mlow : 7 ≤ m := by rw [←eq]; dsimp [U]; omega
    have mhigh := lt p hp
    change U p < (n:ℤ)+12-9 at low
    let c := (m-7).toNat
    have cm : (c:ℤ)+7=m := by dsimp [c]; omega
    refine ⟨c,by omega,shiftT (-m) (tile g d),?_,by rw [cm,shift_combine,add_neg_cancel,shift_zero]⟩
    apply (stock_spec _).mpr
    refine ⟨⟨?_,?_⟩,g,_,shift_pose ..⟩
    · intro r hr
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
      have rect := (rectangle ..).mp (sub hv)
      have hmin := lt v hv
      obtain ⟨span,_,_⟩ := tile_spans hv hq (Side n)
      rw [abs_le,eq] at span
      dsimp [shiftP,U] at hmin span ⊢
      omega
    · exact ⟨_,mem_image_of_mem _ hq,by dsimp [shiftP]; dsimp [U] at eq; omega⟩
  · rintro ⟨c,hc,s,hs,rfl⟩
    obtain ⟨size,g,d,rfl⟩ := (stock_spec _).mp hs
    let b := (c:ℤ)+7
    have all (p) (hp : p∈shiftT b (tile g d)) : p∈zone n 0 := by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
      obtain ⟨x,xx,y,yy⟩ := size.1 v hv
      obtain ⟨eq,ne⟩ := tile_phase hv
      apply (rectangle ..).mpr
      dsimp [shiftP,b]
      omega
    apply mem_filter.mpr
    refine ⟨(mem_placements_iff ..).mpr ⟨fun p hp => (zone_iff.mp (all p hp)).1,g,_,shift_pose ..⟩,
      fun p hp => all p hp,?_⟩
    obtain ⟨p,hp,small⟩ := size.2
    have ps := size.1 p hp
    refine ⟨shiftP b p,mem_image_of_mem _ hp,?_⟩
    change (p.1+3*b)/3 < (n:ℤ)+12-9
    dsimp [b]
    omega

end KnechtGeometry

namespace KnechtGeometry
variable [refWidth : FrameReference]
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset

def localPlot (x : ℕ) := shiftP 7 (rawCell x)
def chartPlot (n : ℕ) (i : Fin 3) : ℕ ↪ Point where
  toFun x := chartCell n i (localPlot x)
  inj' := (chartCell_inj n i).comp ((shift_inj 7).comp rawCell_inj)

theorem view_side {n p} (i : Fin 3) :
    Rgn n i p ↔ straight (Side n) (U (localView (Side n) p i)) (V (localView (Side n) p i)) := by
  change region (Side n) (U p) (V p) (W (Side n) p) (Phase p) ⟨i.val,by omega⟩ ↔ _
  fin_cases i <;> simp [region,localView,U,V,W,rotate]

theorem view_long (n : ℕ) (p : Point) (i : Fin 3) :
    longitudinal n p i = U (localView (Side n) p i) := by
  fin_cases i <;> rfl

theorem in_chart_zone {n i p} : chartCell n i p∈zone n i ↔ p∈zone n 0 := by
  rw [zone_iff,zone_iff,view_side,view_side]
  change _ ∧ straight (Side n) (U ((viewEquiv n i) ((viewEquiv n i).symm p))) (V ((viewEquiv n i) ((viewEquiv n i).symm p))) ↔ p∈frame n ∧ straight (Side n) (U p) (V p)
  rw [Equiv.apply_symm_apply]
  refine and_congr_left' ⟨fun h => ?_,view_frame (opposite i)⟩
  have h' := view_frame i h
  change (viewEquiv n i) ((viewEquiv n i).symm p) ∈ frame n at h'
  rwa [Equiv.apply_symm_apply] at h'

theorem middle_interchange (n : ℕ) (i : Fin 3) (t : Finset Point) :
    chartTile n i t∈middle n i ↔ t∈middle n 0 := by
  classical
  simp only [middle,mem_filter,chartTile,view_membership]
  congr! 1
  constructor
  · rintro ⟨sub,p,hp,hl⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    refine ⟨fun x hx => in_chart_zone.mp (sub ((chart_mem_iff.mpr hx):chartCell n i x ∈ _)),v,hv,?_⟩
    rw [view_long] at hl
    change U ((viewEquiv n i) ((viewEquiv n i).symm v)) < _ at hl
    rwa [Equiv.apply_symm_apply] at hl
  · rintro ⟨sub,p,hp,hl⟩
    refine ⟨?_,chartCell n i p,chart_mem_iff.mpr hp,?_⟩
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact in_chart_zone.mpr (sub hx)
    · rw [view_long]
      change U ((viewEquiv n i) ((viewEquiv n i).symm p))<_
      rw [Equiv.apply_symm_apply]; exact hl

theorem middle_chart (n : ℕ) (i : Fin 3) : middle n i = (middle n 0).image (chartTile n i) := by
  ext t
  constructor
  · intro ht
    have eq : chartTile n i (readTile n i t)=t := tile_recover ..
    exact mem_image.mpr ⟨_,(middle_interchange ..).mp (eq.symm ▸ ht), eq⟩
  · intro ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact (middle_interchange ..).mpr hv

theorem plot_catalog {n : ℕ} (hn : 6 ≤ n) (i : Fin 3) :
    ((codes (n-4)).image support).image (Finset.map (chartPlot n i))=middle n i := by
  rw [middle_chart n i,middle_stock n hn]
  have shift : (fun s => (s.image support).image (Finset.map (chartPlot n i))) =
      fun s : Finset ℕ => ((s.image unpack).image (shiftT 7)).image (chartTile n i) := by
    funext s
    simp only [image_image]
    apply image_congr
    intro v _
    change (support v).map (chartPlot n i) = chartTile n i (shiftT 7 (unpack v))
    simp only [Finset.map_eq_image,shiftT,chartTile,readTile,unpack,image_image]
    rfl
  rw [congrFun shift (codes (n-4)),codes_catalog]
  apply congrArg (image (chartTile n i))
  ext t
  simp only [mem_image,mem_biUnion,mem_range]
  constructor
  · rintro ⟨v,⟨c,hc,s,hs,rfl⟩,rfl⟩
    exact ⟨c,hc,s,hs,by rw [shift_combine,add_comm]⟩
  · rintro ⟨c,hc,s,hs,rfl⟩
    exact ⟨_,⟨c,hc,s,hs,rfl⟩,by rw [shift_combine,add_comm]⟩

end KnechtGeometry

namespace KnechtGeometry
variable [refWidth : FrameReference]
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset

def rightPoint (x : ℕ) : Point := ((rawCell x).2,27-(rawCell x).1-(rawCell x).2)
def inPort (c : OptionChoice) : Finset ℕ := (range 16).filter fun j => localPlot j ∈ c.val.biUnion id
def outPort (c : OptionChoice) : Finset ℕ := (range 16).filter fun j => rightPoint j ∉ c.val.biUnion id

theorem plot_mem (n : ℕ) (i : Fin 3) (x : ℕ) : chartPlot n i x∈zone n i ↔ x<8*(n-2) := by
  change chartCell n i _∈zone n i ↔ _
  rw [in_chart_zone,rectangle]
  dsimp [localPlot,shiftP,rawCell]
  omega

theorem plot_zone (n : ℕ) (hn : 6 ≤ n) (i : Fin 3) :
    (range (8*(n-2))).map (chartPlot n i)=zone n i := by
  ext p
  constructor
  · intro hp
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
    exact (plot_mem ..).mpr (mem_range.mp hx)
  · intro hp
    let q := localView (Side n) p i
    have ep : chartCell n i q=p := reverse_view ..
    have qz : q∈zone n 0 := in_chart_zone.mp (ep.symm ▸ hp)
    obtain ⟨hf,hr⟩ := zone_iff.mp qz
    obtain ⟨⟨c,b⟩,eq⟩ := (stripEquiv n hn).surjective ⟨q,hf,hr⟩
    have val := congrArg Subtype.val eq
    change stripPoint c.val b.val=q at val
    let x := 8*c.val+b.val
    have eqx : localPlot x=stripPoint c.val b.val := by
      apply Prod.ext <;> dsimp [localPlot,rawCell,shiftP,stripPoint,x] <;> omega
    exact mem_map.mpr ⟨x,mem_range.mpr (by dsimp [x]; omega),by change chartCell n i (localPlot x)=_; rw [eqx,val,ep]⟩

theorem view_here (n : ℕ) (i : Fin 3) (x : ℕ) :
    localView (Side n) (chartPlot n i x) i=localPlot x := (viewEquiv n i).apply_symm_apply _

theorem view_next (n : ℕ) (i : Fin 3) (x : ℕ) :
    localView (Side n) (chartPlot n i x) (next i)=rotate (Side n) (localPlot x) := by
  fin_cases i <;> apply Prod.ext <;> simp [chartPlot,chartCell,opposite,next,localView,rotate]
  ring

theorem view_prev (n : ℕ) (i : Fin 3) (x : ℕ) :
    localView (Side n) (chartPlot n i x) (prev i)=rotate (Side n) (rotate (Side n) (localPlot x)) := by
  fin_cases i <;> apply Prod.ext <;> simp [chartPlot,chartCell,opposite,prev,localView,rotate]

theorem right_local {n x : ℕ} (hn : 6 ≤ n) (hx : 8*(n-4)≤x) :
    rotate (Side n) (localPlot x) = rightPoint (x-8*(n-4)) := by
  apply Prod.ext <;> dsimp [rotate,localPlot,Side,rightPoint,rawCell,shiftP] <;> omega

theorem port_pads {n x : ℕ} (hn : 6 ≤ n) (hx : x<8*(n-2)) (i : Fin 3) :
    (pad (localView (Side n) (chartPlot n i x) i) ↔ x<16) ∧
    (pad (localView (Side n) (chartPlot n i x) (next i)) ↔ 8*(n-4)≤x) ∧
    ¬pad (localView (Side n) (chartPlot n i x) (prev i)) := by
  rw [view_here,view_next,view_prev]
  let col := x/8
  let bit : Fin 8 := ⟨x%8,by omega⟩
  have rep : x=8*col+bit.val := by dsimp [bit,col]; omega
  generalize col=cc at rep
  generalize bit=bb at rep
  clear_value bit col
  rw [rep] at hx ⊢
  fin_cases bb <;> dsimp [pad,U,V,Phase,rotate,Side,rawCell,shiftP,localPlot] <;> omega

theorem either_side (i j : Fin 3) : j=i ∨ j=next i ∨ j=prev i := by
  fin_cases i <;> fin_cases j <;> decide

theorem strip_ink {n x : ℕ} (hn : 6 ≤ n) (hx : x<8*(n-2)) (s : Configuration) (i : Fin 3) :
    chartPlot n i x ∈ (assembled n s).biUnion id ↔
      x∈inPort (s i) ∨ (8*(n-4)≤x ∧ x-8*(n-4)∉outPort (s (next i))) := by
  classical
  have hf := (zone_iff.mp ((plot_mem n i x).mpr hx)).1
  obtain ⟨left,right,prevN⟩ := port_pads hn hx i
  by_cases lx : x<16
  · have out : ¬8*(n-4)≤x := by omega
    simp only [out,false_and,or_false,inPort,mem_filter,mem_range,lx,true_and]
    rw [ink_iff hn s i hf (left.mpr lx),view_here]
  · by_cases rx : 8*(n-4)≤x
    · have short : x-8*(n-4)<16 := by omega
      simp only [inPort,outPort,mem_filter,mem_range,lx,false_and,false_or,rx,true_and,short,not_not]
      rw [ink_iff hn s (next i) hf (right.mpr rx),view_next,right_local hn rx]
    · simp only [inPort,mem_filter,mem_range,lx,false_and,rx,or_self]
      apply iff_false_intro
      intro mem
      obtain ⟨t,ht,pt⟩ := mem_biUnion.mp mem
      obtain ⟨j,v,hv,rfl⟩ := assembled_iff.mp ht
      have here : localView (Side n) (chartPlot n i x) j ∈ v := by rw [←read_chart n j v]; exact mem_image_of_mem _ pt
      have hpad := ((catalogue_iff hn).mp ((mem_partials.mp (s j).property).1 hv)).2.1 _ here
      rcases either_side i j with rfl|rfl|rfl
      · exact lx (left.mp hpad)
      · exact rx (right.mp hpad)
      · exact prevN hpad

end KnechtGeometry

namespace KnechtGeometry
variable [refWidth : FrameReference]
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset

def crossCode (m : ℕ) := shiftT 5 (unpack m)
def across (t : Finset Point) : Prop := (∀ p∈t, 15≤p.1 ∧ p.1<33 ∧ 0≤p.2 ∧ p.2<12) ∧
    (∃ p∈t, p.1<21) ∧ ∃ p∈t, 21≤p.1
instance (t : Finset Point) : Decidable (across t) := inferInstanceAs (Decidable (_∧_))

private theorem offsets : ∀ g : Pose, |(orient g (1,1)).1|≤2 ∧ |(orient g (1,1)).2|≤2 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem port_table : ∀ g : Pose, ∀ a : Fin 8, ∀ b : Fin 5,
    let t := tile g (a.val+4,b.val)
    across t → t∈incomingTiles.toFinset.image crossCode := by decide +kernel

theorem entry_code {t : Finset Point} (ht : t∈catalogue) {x : ℕ} (hx : x<16) (hit : localPlot x∈t) :
    ∃ m ∈ incomingTiles, crossCode m=t := by
  obtain ⟨placement,rule⟩ := (catalogue_iff (n:=refWidth.width) (by have := refWidth.large; omega)).mp ht
  have width_large := refWidth.large
  have st : straight (Side refWidth.width) (U (localPlot x)) (V (localPlot x)) := by dsimp [straight,Side,U,V,localPlot,shiftP,rawCell]; omega
  have xr : 21≤(localPlot x).1 ∧ (localPlot x).1<27 := by dsimp [localPlot,shiftP,rawCell]; omega
  have ac : across t := by
    obtain ⟨sub,g,d,te⟩ := (mem_placements_iff ..).mp placement
    refine ⟨?_,?_,⟨_,hit,xr.1⟩⟩
    · intro p hp
      have z := (mem_frame_iff ..).mp (sub hp)
      have padp := rule.1 p hp
      have span := (tile_spans (te ▸ hp) (te ▸ hit) (Side refWidth.width)).1
      rw [abs_le] at span
      dsimp [U,V,pad] at span padp
      omega
    · obtain ⟨p,hp,cen⟩ | tail := rule.2
      · exact ⟨p,hp,by dsimp [central,corner,U] at cen; omega⟩
      · have se := (tail _ hit).1
        dsimp [U] at se; omega
  obtain ⟨_,g,⟨a,b⟩,rfl⟩ := (mem_placements_iff ..).mp placement
  obtain ⟨x₁,x₂,y₁,y₂⟩ := ac.1 _ (anchor_mem g (a,b))
  obtain ⟨o₁,o₂⟩ := offsets g
  dsimp [move] at x₁ x₂ y₁ y₂
  rw [abs_le] at o₁ o₂
  let A : Fin 8 := ⟨(a-4).toNat,by omega⟩
  let B : Fin 5 := ⟨b.toNat,by omega⟩
  have aa : (A.val:ℤ)+4=a := by dsimp [A]; omega
  have bb : (B.val:ℤ)=b := by dsimp [B]; omega
  have h := port_table g A B
  rw [aa,bb] at h
  simpa using h ac

theorem cross_inj : Function.Injective crossCode := (Finset.image_injective (shift_inj 5)).comp
  ((Finset.image_injective rawCell_inj).comp support_inj)

private theorem high_cells (m i : ℕ) : localPlot i∈crossCode m ↔ i+16∈support m := by
  have eq : localPlot i = shiftP 5 (rawCell (i+16)) := by
    apply Prod.ext <;> dsimp [localPlot,shiftP,rawCell] <;> omega
  rw [eq]
  change shiftP 5 _∈((support m).image rawCell).image (shiftP 5) ↔ _
  rw [(shift_inj 5).mem_finset_image,rawCell_inj.mem_finset_image]

private theorem incoming_bounded : ∀ m∈incomingTiles, ∀ j∈support m, j<32 := by decide +kernel
private theorem incoming_nodup : incomingTiles.Nodup := by decide +kernel

def picked (c : OptionChoice) := incomingTiles.filter (fun m => crossCode m∈c.val)

private theorem picked_free (c : OptionChoice) : (picked c).Pairwise (fun a b => a &&& b=0) := by
  apply (list_disjoint (incoming_nodup.filter _)).mpr
  intro x hx y hy ne
  have eq : Disjoint (crossCode x) (crossCode y) := (mem_partials.mp c.property).2.2 _ (by simpa [picked] using (List.mem_filter.mp hx).2) _
    (by simpa [picked] using (List.mem_filter.mp hy).2) (cross_inj.ne ne)
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact Finset.disjoint_left.mp eq (mem_image_of_mem _ (mem_image_of_mem _ hi)) (mem_image_of_mem _ (mem_image_of_mem _ hj))

private theorem fold_ink (xs : List ℕ) : xs.foldl (· ||| ·) 0 = occ xs := by
  have aux (s) : xs.foldl (· ||| ·) s = s ||| occ xs := by
    induction xs generalizing s with
    | nil => simp [occ]
    | cons x xs ih => rw [List.foldl_cons,ih,occ,Nat.or_assoc]
  simpa using aux 0

theorem in_state (c : OptionChoice) : ∃ s : State, mask s=encode (inPort c) := by
  apply (entrance_iff _).mpr
  refine ⟨picked c,List.filter_sublist,picked_free c,?_⟩
  apply support_inj
  rw [support_encode,fold_ink]
  ext i
  rw [mem_support]
  change ((occ (picked c)) / 2^16).testBit i = true ↔ _
  rw [Nat.testBit_div_two_pow]
  rw [←mem_support]
  rw [support_occ,mem_biUnion]
  constructor
  · rintro ⟨m,hm,hi⟩
    obtain ⟨inc,member⟩ := List.mem_filter.mp (List.mem_toFinset.mp hm)
    have bound := incoming_bounded m inc _ hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),mem_biUnion.mpr ⟨crossCode m,of_decide_eq_true member,(high_cells m i).mpr hi⟩⟩
  · intro h
    obtain ⟨bound,covered⟩ := mem_filter.mp h
    obtain ⟨t,ht,hit⟩ := mem_biUnion.mp covered
    obtain ⟨m,inc,rfl⟩ := entry_code ((mem_partials.mp c.property).1 ht) (mem_range.mp bound) hit
    exact ⟨m,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨inc,by simpa using ht⟩),(high_cells ..).mp hit⟩

end KnechtGeometry

namespace KnechtSphinx
open Finset SphinxSeed

theorem desired_mem (k t x : ℕ) : x∈support (desired k t) ↔ x<8*k ∨ (8*k≤x ∧ x-8*k∈support t) := by
  induction k generalizing x with
  | zero => simp [desired]
  | succ k ih =>
    rw [mem_support]
    change (255+2^8*desired k t).testBit x = true ↔ _
    rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ (by decide : 255 < 2^8)]
    by_cases hx : x<8
    · rw [if_pos hx]
      have h : Nat.testBit (2^8-1) x = true := by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hx
      change Nat.testBit 255 x = true at h
      simp only [h,true_iff]; left; omega
    · rw [if_neg hx]
      rw [←mem_support]
      rw [ih]
      have eq : x-8-8*k=x-8*(k+1) := by omega
      rw [eq,show x-8<8*k ↔ x<8*(k+1) by omega,show 8*k≤x-8 ↔ 8*(k+1)≤x by omega]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem closed_exits : ∀ s : State, ∀ u∈exits (mask s), u.2∈(univ : Finset State).image mask := by decide +kernel


private theorem endpoint_of_mask (k b t : ℕ) (xs : List (List ℕ))
    (start : ∃ v : State, mask v=b) (path : xs∈routes k b t) : ∃ v : State, mask v=t := by
  induction k generalizing xs b with
  | zero =>
    by_cases e : b=t
    · exact e ▸ start
    · simp [routes,e] at path
  | succ k ih =>
    cases xs with
    | nil =>
      rw [routes,mem_biUnion] at path
      obtain ⟨e,_,member⟩ := path
      obtain ⟨ys,_,eq⟩ := mem_image.mp member
      cases eq
    | cons row rest =>
      have step : ∃ u, (row,u) ∈ exits b ∧ rest ∈ routes k u t := by
        with_reducible exact (routes_cons k b t row rest).mp path
      obtain ⟨u,eu,rs⟩ := step
      obtain ⟨v,hv⟩ := start
      have allowed : (row,u) ∈ exits (mask v) := hv.symm ▸ eu
      obtain ⟨w,_,eq⟩ := mem_image.mp (closed_exits v (row,u) allowed)
      exact ih u rest ⟨w,eq⟩ rs

theorem endpoint_state (k : ℕ) (s : State) {t xs} (h : xs∈routes k (mask s) t) :
    ∃ v : State, mask v=t := endpoint_of_mask k (mask s) t xs ⟨s,rfl⟩ h

end KnechtSphinx
namespace KnechtGeometry
variable [refWidth : FrameReference]
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset

def sourcePort (s : Configuration) (i : Fin 3) := encode (inPort (s i))
def destPort (s : Configuration) (i : Fin 3) := encode (outPort (s (next i)))

theorem port_fits {n : ℕ} (hn : 6≤n) (s : Configuration) (i : Fin 3) :
    support (sourcePort s i) ⊆ support (desired (n-4) (destPort s i)) := by
  rw [sourcePort,support_encode]
  intro x hx
  apply (desired_mem ..).mpr
  left; have b := mem_range.mp (mem_filter.mp hx).1; omega

theorem strip_cells {n : ℕ} (hn : 6≤n) (s : Configuration) (i : Fin 3) :
    (targetCells (n-4) (sourcePort s i) (destPort s i)).map (chartPlot n i) = residual n s ∩ zone n i := by
  have mem (x : ℕ) : x∈targetCells (n-4) (sourcePort s i) (destPort s i) ↔
      x<8*(n-2) ∧ chartPlot n i x∉(assembled n s).biUnion id := by
    simp only [targetCells,mem_sdiff,desired_mem,sourcePort,destPort,support_encode]
    have len (j) (h : j∈outPort (s (next i))) := mem_range.mp (mem_filter.mp h).1
    by_cases inRange : x<8*(n-2)
    · rw [strip_ink hn inRange s i]
      by_cases h : x<8*(n-4)
      · have q : ¬8*(n-4)≤x := by omega
        simp [inRange,h,q]
      · have q : 8*(n-4)≤x := by omega
        simp [inRange,h,q,and_comm]
    · have high : ¬x<8*(n-4) := by omega
      have notLast : x-8*(n-4)∉outPort (s (next i)) := fun h => by have := len _ h; omega
      simp [inRange,high,notLast]
  ext p
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    obtain ⟨b,free⟩ := (mem x).mp hx
    have z := (plot_mem n i x).mpr b
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨(zone_iff.mp z).1,free⟩,z⟩
  · intro h
    obtain ⟨r,z⟩ := mem_inter.mp h
    rw [←plot_zone n hn i] at z
    obtain ⟨x,hx,rfl⟩ := mem_map.mp z
    exact mem_map.mpr ⟨x,(mem x).mpr ⟨mem_range.mp hx,(mem_sdiff.mp r).2⟩,rfl⟩

theorem factor_routes {n : ℕ} (hn : 6≤n) (s : Configuration) (i : Fin 3) :
    factor n s i = (routes (n-4) (sourcePort s i) (destPort s i)).card := by
  rw [routes_count _ _ _ (port_fits hn s i)]
  have eq := family_image (chartPlot n i) ((codes (n-4)).image support) (targetCells (n-4) (sourcePort s i) (destPort s i))
  rw [plot_catalog hn i,strip_cells hn s i] at eq
  exact eq

end KnechtGeometry

namespace KnechtGeometry
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset

def rawRef (p : Point) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1%3=p.2%3 ∧ p.1%3≠0
def outWing (p : Point) : Prop := 7 ≤ U p ∧ U p <9 ∧ V p<4
def refCells : Finset Point := (range 48 ×ˢ range 48).image (fun z => ((z.1:ℤ),(z.2:ℤ)))
instance (p : Point) : Decidable (rawRef p) := inferInstanceAs (Decidable (_∧_))
instance (p : Point) : Decidable (central p) := inferInstanceAs (Decidable (_∧_))
def core : Finset Point := refCells.filter (fun p => rawRef p ∧ central p)


private theorem ref_iff (p : Point) : p∈refCells ↔ 0≤p.1 ∧ p.1<48 ∧ 0≤p.2 ∧ p.2<48 := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    simp only [mem_range] at ha hb
    dsimp; omega
  · rintro ⟨a,b,c,d⟩
    exact mem_image.mpr ⟨(p.1.toNat,p.2.toNat),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
      Prod.ext (Int.toNat_of_nonneg a) (Int.toNat_of_nonneg c)⟩

variable [refWidth : KnechtGeometry.FrameReference]

theorem core_iff (p : Point) : p∈core ↔ p∈frame refWidth.width ∧ central p := by
  have width_large := refWidth.large
  rw [core,mem_filter,ref_iff,mem_frame_iff]
  dsimp [rawRef,central,corner,U,V,Phase]
  omega

theorem port_local (p : Point) : (∃ j<16,localPlot j=p) ↔ rawRef p ∧ outWing p := by
  constructor
  · rintro ⟨j,hj,rfl⟩
    dsimp [rawRef,outWing,localPlot,rawCell,shiftP,U,V]
    omega
  · rintro ⟨⟨u,v,eq,ne⟩,h⟩
    dsimp [outWing,U,V] at h
    let j := (8*(p.1/3-7)+2*(p.2/3)+p.1%3-1).toNat
    refine ⟨j,by dsimp [j]; omega,?_⟩
    apply Prod.ext <;> dsimp [localPlot,rawCell,shiftP,j] <;> omega

instance (p : Point) : Decidable (terminal p) := inferInstanceAs (Decidable (_∧_))
theorem port_right (p : Point) : (∃ j<16,rightPoint j=p) ↔ rawRef p ∧ terminal p := by
  constructor
  · rintro ⟨j,hj,rfl⟩
    interval_cases j <;> decide
  · rintro ⟨⟨x,y,eq,ne⟩,h⟩
    unfold terminal U V Phase at h
    obtain a|a|a|a : p.1/3=0 ∨ p.1/3=1 ∨ p.1/3=2 ∨ p.1/3=3 := by omega
    all_goals obtain e|e : p.1%3=1 ∨ p.1%3=2 := by omega
    all_goals obtain f|f : p.1/3+p.2/3+p.1%3=9 ∨ p.1/3+p.2/3+p.1%3=8 := by omega
    · exact ⟨0,by decide,Prod.ext (by norm_num [rightPoint,rawCell]; omega) (by norm_num [rightPoint,rawCell]; omega)⟩
    · exact ⟨8,by decide,Prod.ext (by norm_num [rightPoint,rawCell]; omega) (by norm_num [rightPoint,rawCell]; omega)⟩
    · exact ⟨1,by decide,Prod.ext (by norm_num [rightPoint,rawCell]; omega) (by norm_num [rightPoint,rawCell]; omega)⟩
    · exact ⟨9,by decide,Prod.ext (by norm_num [rightPoint,rawCell]; omega) (by norm_num [rightPoint,rawCell]; omega)⟩
    · exact ⟨2,by decide,Prod.ext (by norm_num [rightPoint,rawCell]; omega) (by norm_num [rightPoint,rawCell]; omega)⟩
    · exact ⟨10,by decide,Prod.ext (by norm_num [rightPoint,rawCell]; omega) (by norm_num [rightPoint,rawCell]; omega)⟩
    · exact ⟨3,by decide,Prod.ext (by norm_num [rightPoint,rawCell]; omega) (by norm_num [rightPoint,rawCell]; omega)⟩
    · exact ⟨11,by decide,Prod.ext (by norm_num [rightPoint,rawCell]; omega) (by norm_num [rightPoint,rawCell]; omega)⟩
    · exact ⟨4,by decide,Prod.ext (by norm_num [rightPoint,rawCell]; omega) (by norm_num [rightPoint,rawCell]; omega)⟩
    · exact ⟨12,by decide,Prod.ext (by norm_num [rightPoint,rawCell]; omega) (by norm_num [rightPoint,rawCell]; omega)⟩
    · exact ⟨5,by decide,Prod.ext (by norm_num [rightPoint,rawCell]; omega) (by norm_num [rightPoint,rawCell]; omega)⟩
    · exact ⟨13,by decide,Prod.ext (by norm_num [rightPoint,rawCell]; omega) (by norm_num [rightPoint,rawCell]; omega)⟩
    · exact ⟨6,by decide,Prod.ext (by norm_num [rightPoint,rawCell]; omega) (by norm_num [rightPoint,rawCell]; omega)⟩
    · exact ⟨14,by decide,Prod.ext (by norm_num [rightPoint,rawCell]; omega) (by norm_num [rightPoint,rawCell]; omega)⟩
    · exact ⟨7,by decide,Prod.ext (by norm_num [rightPoint,rawCell]; omega) (by norm_num [rightPoint,rawCell]; omega)⟩
    · exact ⟨15,by decide,Prod.ext (by norm_num [rightPoint,rawCell]; omega) (by norm_num [rightPoint,rawCell]; omega)⟩

theorem right_inj : Function.Injective rightPoint := by
  intro x y eq
  apply rawCell_inj
  change ((rawCell x).2,27-(rawCell x).1-(rawCell x).2) = ((rawCell y).2,27-(rawCell y).1-(rawCell y).2) at eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  exact Prod.ext (by omega) a

end KnechtGeometry

namespace KnechtGeometry
variable [refWidth : FrameReference]
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset

def ink (c : OptionChoice) := c.val.biUnion id
def profileBoard (A B : Finset ℕ) := core ∪ (A.image localPlot ∪ ((range 16) \ B).image rightPoint)

theorem local_inj : Function.Injective localPlot := (shift_inj 7).comp rawCell_inj

theorem dis_core_left (p : Point) (hc : p∈core) (j : ℕ) (hj : j<16) : localPlot j ≠ p := by
  rintro rfl
  have h := (core_iff ..).mp hc
  have w := ((port_local ..).mp ⟨j,hj,rfl⟩).2
  dsimp [central,corner,outWing] at *
  omega

theorem dis_core_right (p : Point) (hc : p∈core) (j : ℕ) (hj : j<16) : rightPoint j ≠ p := by
  rintro rfl
  have h := ((core_iff ..).mp hc).2
  have hf := (mem_frame_iff ..).mp ((core_iff ..).mp hc).1
  have w := ((port_right ..).mp ⟨j,hj,rfl⟩).2
  dsimp [central,corner,terminal,U,V,Phase] at h w
  omega

theorem dis_ends (j k : ℕ) (hj : j<16) (hk : k<16) : localPlot j≠rightPoint k := by
  intro eq
  have h := ((port_local ..).mp ⟨j,hj,eq⟩).2
  have h' := ((port_right ..).mp ⟨k,hk,rfl⟩).2
  dsimp [terminal,outWing] at h h'
  omega

theorem on_left {A B : Finset ℕ} (_hA : A⊆range 16) {j : ℕ} (hj : j<16) :
    localPlot j∈profileBoard A B ↔ j∈A := by
  simp only [profileBoard,mem_union]
  rw [local_inj.mem_finset_image]
  constructor
  · rintro (hc|h|hr)
    · exact (dis_core_left _ hc j hj rfl).elim
    · exact h
    · obtain ⟨k,hk,eq⟩ := mem_image.mp hr
      exact (dis_ends j k hj (mem_range.mp (mem_sdiff.mp hk).1) eq.symm).elim
  · exact fun h => Or.inr (Or.inl h)

theorem on_right {A B : Finset ℕ} (hA : A⊆range 16) {j : ℕ} (hj : j<16) :
    rightPoint j∈profileBoard A B ↔ j∉B := by
  simp only [profileBoard,mem_union]
  rw [right_inj.mem_finset_image,mem_sdiff]
  constructor
  · rintro (hc|hl|h)
    · exact (dis_core_right _ hc j hj rfl).elim
    · obtain ⟨k,hk,eq⟩ := mem_image.mp hl
      exact (dis_ends k j (mem_range.mp (hA hk)) hj eq).elim
    · exact h.2
  · exact fun h => Or.inr (Or.inr ⟨mem_range.mpr hj,h⟩)

private theorem all_ink (c : OptionChoice) (p : Point) (hp : p∈ink c) :
    p∈core ∨ (∃ j<16,localPlot j=p) ∨ (∃ k<16,rightPoint k=p) := by
  obtain ⟨t,ht,pt⟩ := mem_biUnion.mp hp
  have hc := (mem_partials.mp c.property).1 ht
  obtain ⟨ps,rule⟩ := (catalogue_iff (n:=refWidth.width) (by have := refWidth.large; omega)).mp hc
  have hf := ((mem_placements_iff ..).mp ps).1 pt
  obtain ⟨x,y,mod,ne,_,_⟩ := (mem_frame_iff ..).mp hf
  have raw : rawRef p := ⟨x,y,mod,ne⟩
  have hpad := rule.1 p pt
  have ph := (cell_coords hf).2.2.2.2.1
  rw [core_iff, port_local,port_right]
  dsimp [pad] at hpad
  dsimp [central,corner,outWing,terminal]
  by_cases h : central p
  · exact Or.inl ⟨hf,h⟩
  · right
    by_cases w : outWing p
    · exact Or.inl ⟨raw,w⟩
    · exact Or.inr ⟨raw,by dsimp [outWing] at w; dsimp [central,corner] at h; omega⟩

theorem ink_eq {A B : Finset ℕ} (hA : A⊆range 16) (hB : B⊆range 16) (c : OptionChoice) :
    ink c=profileBoard A B ↔ core⊆ink c ∧ inPort c=A ∧ outPort c=B := by
  classical
  constructor
  · intro eq
    refine ⟨eq ▸ subset_union_left,?_,?_⟩
    · ext j
      change (j∈(range 16).filter (fun j => localPlot j∈ink c)) ↔ _
      rw [mem_filter,eq,mem_range]
      by_cases h : j<16
      · simp [h,on_left hA h]
      · have none := fun (ha : j∈A) => h (mem_range.mp (hA ha))
        simp only [h,false_and,false_iff]
        exact none
    · ext j
      change (j∈(range 16).filter (fun j => rightPoint j∉ink c)) ↔ _
      rw [mem_filter,eq,mem_range]
      by_cases h : j<16
      · simp [h,on_right hA h]
      · have none := fun (hb : j∈B) => h (mem_range.mp (hB hb))
        simp only [h,false_and,false_iff]
        exact none
  · rintro ⟨coreSub,left,right⟩
    ext p
    constructor
    · intro h
      rcases all_ink c p h with hc|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
      · exact mem_union_left _ hc
      · apply (on_left hA hj).mpr
        exact left ▸ mem_filter.mpr ⟨mem_range.mpr hj,h⟩
      · apply (on_right hA hj).mpr
        rw [←right]; exact fun no => (mem_filter.mp no).2 h
    · intro h
      rcases mem_union.mp h with hc|sides
      · exact coreSub hc
      rcases mem_union.mp sides with l|r
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp l
        rw [←left] at hj; exact (mem_filter.mp hj).2
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp r
        by_contra hx
        have jIn : j∈outPort c := mem_filter.mpr ⟨(mem_sdiff.mp hj).1,hx⟩
        rw [right] at jIn
        exact (mem_sdiff.mp hj).2 jIn


end KnechtGeometry

namespace KnechtGeometry
variable [refWidth : FrameReference]
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset
noncomputable def chamber (A B : Finset ℕ) := family catalogue (profileBoard A B)

private theorem mem_chamber {A B : Finset ℕ} {S : Finset (Finset Point)} :
    S∈chamber A B ↔ S⊆catalogue ∧ S.biUnion id=profileBoard A B ∧ ∀ v∈S,∀ w∈S,v≠w → Disjoint v w := by
  rw [chamber,mem_family]

private theorem chosen_family {A B : Finset ℕ} (hA : A⊆range 16) (hB : B⊆range 16)
    (c : OptionChoice) (h : core⊆ink c ∧ inPort c=A ∧ outPort c=B) : c.val ∈ chamber A B := by
  rw [chamber,mem_family]
  have hc : c.val ∈ partials catalogue (frame refWidth.width) := by simpa only [cornerOptions] using c.property
  obtain ⟨sub,_,dis⟩ := mem_partials.mp hc
  exact ⟨sub,by simpa only [ink] using (ink_eq hA hB c).mpr h,dis⟩

private theorem cover_option {A B : Finset ℕ} (c : ↥(chamber A B)) : c.val ∈ cornerOptions := by
  rw [cornerOptions,mem_partials]
  have h := (mem_chamber (A:=A) (B:=B) (S:=c.val)).mp c.property
  refine ⟨h.1,?_,h.2.2⟩
  intro p hp
  obtain ⟨t,ht,pt⟩ := mem_biUnion.mp hp
  exact ((mem_placements_iff refWidth.width t).mp ((catalogue_iff (n:=refWidth.width) (by have := refWidth.large; omega)).mp (h.1 ht)).1).1 pt

private theorem cover_profile {A B : Finset ℕ} (hA : A⊆range 16) (hB : B⊆range 16)
    (c : ↥(chamber A B)) :
    let d : OptionChoice := ⟨c.val,cover_option c⟩
    core⊆ink d ∧ inPort d=A ∧ outPort d=B := by
  apply (ink_eq hA hB _).mp
  have h := (mem_chamber (A:=A) (B:=B) (S:=c.val)).mp c.property
  simpa only [ink] using h.2.1

private def selectEquiv {α : Type*} {A B : Finset α} {P : (↥A) → Prop}
    (iff : ∀ c : ↥A, P c ↔ c.val ∈ B) (sub : B ⊆ A) : {c : ↥A // P c} ≃ ↥B where
  toFun c := ⟨c.val.val,(iff c.val).mp c.property⟩
  invFun c := ⟨⟨c.val,sub c.property⟩,(iff ⟨c.val,sub c.property⟩).mpr c.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def pair_equiv (A B : Finset ℕ) (hA : A⊆range 16) (hB : B⊆range 16) :
    {c : OptionChoice // core ⊆ ink c ∧ inPort c = A ∧ outPort c = B} ≃ ↥(chamber A B) :=
  selectEquiv (A:=cornerOptions) (B:=chamber A B)
    (P:=fun c => core⊆ink c ∧ inPort c=A ∧ outPort c=B)
    (fun c => ⟨chosen_family hA hB c,fun h => cover_profile hA hB ⟨c.val,h⟩⟩)
    (fun v hv => cover_option (⟨v,hv⟩ : ↥(chamber A B)))

end KnechtGeometry


namespace KnechtGeometry
variable [refWidth : FrameReference]
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset

abbrev PortMask := ↥(range 16).powerset
abbrev PortPair := PortMask × PortMask
abbrev Profile := Fin 3 → PortPair

def localLabel (c : OptionChoice) : PortPair :=
  (⟨inPort c,mem_powerset.mpr (filter_subset ..)⟩,⟨outPort c,mem_powerset.mpr (filter_subset ..)⟩)
def labels (s : Configuration) : Profile := fun i => localLabel (s i)

private theorem complete_iff (s : Configuration) :
    completeCorners s ↔ ∀ i, core⊆ink (s i) := by
  constructor
  · intro h i p hp
    obtain ⟨hf,hc⟩ := (core_iff p).mp hp
    simpa only [ink] using h i p hf hc
  · intro h i p hf hc
    simpa only [ink] using h i ((core_iff p).mpr ⟨hf,hc⟩)

private theorem local_eq (c : OptionChoice) (p : PortPair) :
    localLabel c = p ↔ inPort c=p.1.val ∧ outPort c=p.2.val := by
  constructor
  · intro h
    exact ⟨congrArg (fun z : PortPair => z.1.val) h,congrArg (fun z : PortPair => z.2.val) h⟩
  · rintro ⟨a,b⟩
    exact Prod.ext (Subtype.ext a) (Subtype.ext b)

private noncomputable def configsEquiv (p : Profile) : {s : Configuration // completeCorners s ∧ labels s = p} ≃
    (∀ i, ↥(chamber (p i).1.val (p i).2.val)) :=
  ((Equiv.subtypeEquivRight (p:=fun s : Configuration => completeCorners s ∧ labels s=p)
    (q:=fun s => ∀ i, core⊆ink (s i) ∧ inPort (s i)=(p i).1.val ∧ outPort (s i)=(p i).2.val)
    (fun s => by
      rw [complete_iff,funext_iff]
      exact ⟨fun ⟨h,e⟩ i => ⟨h i,(local_eq ..).mp (e i)⟩,
        fun h => ⟨fun i => (h i).1,fun i => (local_eq ..).mpr (h i).2⟩⟩)).trans
    (Equiv.subtypePiEquivPi (β:=fun _ : Fin 3 => OptionChoice)
      (p:=fun i c => core⊆ink c ∧ inPort c=(p i).1.val ∧ outPort c=(p i).2.val))).trans (Equiv.piCongrRight (fun i => pair_equiv _ _
      (mem_powerset.mp (p i).1.property) (mem_powerset.mp (p i).2.property)))

private theorem regroup {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (P : X → Prop) [DecidablePred P] (L : X → Y) (f : Y → ℕ) :
    (∑ x, if P x then f (L x) else 0) =
    ∑ y, (Fintype.card {x // P x ∧ L x=y}) * f y := by
  classical
  rw [←Finset.sum_fiberwise univ L (fun x => if P x then f (L x) else 0)]
  apply sum_congr rfl
  intro y _
  calc
    _ = ∑ x ∈ univ.filter (fun x => L x=y), if P x then f y else 0 :=
      sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ = ∑ _x ∈ (univ.filter (fun x => L x=y)).filter P, f y := (sum_filter ..).symm
    _ = _ := by
      rw [sum_const,smul_eq_mul]
      congr 1
      rw [←Fintype.card_coe]
      apply Fintype.card_congr
      apply Equiv.subtypeEquivRight
      intro x
      simp [and_comm]

noncomputable def links (k : ℕ) (p : Profile) (i : Fin 3) :=
  (routes k (encode (p i).1.val) (encode (p (next i)).2.val)).card

theorem profile_trace (n : ℕ) (hn : 6≤n) :
    a n = ∑ p : Profile, (∏ i, (chamber (p i).1.val (p i).2.val).card) *
      (links (n-4) p 0 * (links (n-4) p 1 * links (n-4) p 2)) := by
  classical
  rw [fixed_cut n hn]
  simp_rw [factor_routes hn]
  let f := fun p : Profile => links (n-4) p 0 * (links (n-4) p 1 * links (n-4) p 2)
  change (∑ s : Configuration, if completeCorners s then f (labels s) else 0) = _
  rw [regroup]
  apply sum_congr rfl
  intro p _
  rw [Fintype.card_congr (configsEquiv p),Fintype.card_pi]
  simp only [Fintype.card_coe]
  rfl

end KnechtGeometry

namespace KnechtGeometry
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset
instance (p : Point) : Decidable (pad p) := inferInstanceAs (Decidable ((_∧_)∨(_∧_)))
instance (t : Finset Point) : Decidable (cornerRule t) := inferInstanceAs (Decidable ((_ : Prop) ∧ (_ :Prop)))

abbrev LocalPose := Pose × Fin 17 × Fin 17
def localTile (g : LocalPose) := tile g.1 (g.2.1.val,g.2.2.val)
def legalLocal (v : LocalPose) : Prop := cornerRule (localTile v) ∧ ∀p∈localTile v, rawRef p
instance (v : LocalPose) : Decidable (legalLocal v) := inferInstanceAs (Decidable (_∧_))
def localCatalogue := (univ.filter legalLocal).image localTile

private theorem anchor_bounds : ∀ g : Pose, |(orient g (1,1)).1|≤2 ∧ |(orient g (1,1)).2|≤2 := by decide +kernel
variable [refWidth : KnechtGeometry.FrameReference]

private theorem padded_physical {p : Point} (raw : rawRef p) (hi : pad p) : p∈frame refWidth.width := by
  have width_large := refWidth.large
  rw [mem_frame_iff]
  dsimp [pad,U,V,Phase] at hi
  obtain ⟨u,v,e,ne⟩ := raw
  norm_num <;> omega

theorem local_inventory : localCatalogue=catalogue := by
  ext t
  rw [catalogue_iff (n:=refWidth.width) (by have := refWidth.large; omega)]
  constructor
  · rintro ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    obtain ⟨r,cal⟩ := (mem_filter.mp hv).2
    refine ⟨(mem_placements_iff ..).mpr ⟨fun p hp => padded_physical (cal _ hp) (r.1 _ hp),v.1,_,rfl⟩,r⟩
  · rintro ⟨p,r⟩
    obtain ⟨inside,g,⟨x,y⟩,rfl⟩ := (mem_placements_iff ..).mp p
    have h := (mem_frame_iff ..).mp (inside (anchor_mem g (x,y)))
    have hp := r.1 _ (anchor_mem g (x,y))
    obtain ⟨_,_,_,_,big,_⟩ := h
    obtain ⟨a,b⟩ := anchor_bounds g
    rw [abs_le] at a b
    dsimp [move,pad,U,V,Phase] at hp
    have nz := (mem_frame_iff ..).mp (inside (anchor_mem g (x,y)))
    dsimp [move] at nz
    let i : Fin 17 := ⟨x.toNat,by omega⟩
    let j : Fin 17 := ⟨y.toNat,by omega⟩
    have eq : localTile (g,i,j)=tile g (x,y) := by
      change tile g ((x.toNat:ℤ),(y.toNat:ℤ))=_
      rw [Int.toNat_of_nonneg (show 0≤x by omega),Int.toNat_of_nonneg (show 0≤y by omega)]
    refine mem_image.mpr ⟨(g,i,j),mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
    change cornerRule (localTile (g,i,j)) ∧ _
    rw [eq]; refine ⟨r,?_⟩
    intro v hv
    obtain ⟨u,v,e,ne,_,_⟩ := (mem_frame_iff ..).mp (inside hv)
    exact ⟨u,v,e,ne⟩

end KnechtGeometry

namespace KnechtGeometry
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset

def centerGrid : Array Point := #[(1,1),(2,2),(1,4),(2,5),(1,7),(2,8),(1,10),(2,11),(1,13),(2,14),(1,16),(2,17),(1,19),(4,1),(5,2),(4,4),(5,5),(4,7),(5,8),(4,10),(5,11),(4,13),(5,14),(4,16),(7,1),(8,2),(7,4),(8,5),(7,7),(8,8),(7,10),(8,11),(7,13),(10,1),(11,2),(10,4),(11,5),(10,7),(11,8),(10,10),(13,1),(14,2),(13,4),(14,5),(13,7),(14,8),(13,10),(14,11),(16,1),(17,2),(16,4),(17,5),(16,7),(17,8),(16,10),(17,11),(19,1),(20,2),(19,4),(20,5),(19,7),(20,8),(19,10),(20,11)]
def rawPoint (i : ℕ) : Point :=
  if i<16 then localPlot i else if i<32 then rightPoint (i-16) else
    if i<96 then centerGrid[i-32]?.getD (0,0) else (-((i:ℤ)+1),-1)

def rankPoint (p : Point) : ℕ := (0x1e3868c162848800000000000000000000000000000e1828406080800000000000000000000000000000bf7aedcb76acd80000000000000000000000000000af5aad4a74a8d000000000000000000000000000009f3a6cc972a4c80000000000000000000000058b9e3f1e345890e1410000000000000000000142a70ec07ef9ebc76e9cb800000000000000004899a36ddb3568cd93160bd72d000000000000102260cac56a94a84e992a446890a0 >>> (7*(24*(p.1.toNat/3)+2*(p.2.toNat/3)+p.1.toNat%3-1))) &&& 127
private theorem positive_grid : ∀ i : Fin 96, 0 ≤ (rawPoint i).1 := by decide +kernel
private theorem inj_grid (i j : Fin 96) (eq : rawPoint i = rawPoint j) : i=j := by
  have test : ∀ k : Fin 96, rankPoint (rawPoint k)=k.val := by decide +kernel
  apply Fin.ext
  rw [←test i,←test j,eq]
def pointCode : ℕ ↪ Point where
  toFun := rawPoint
  inj' := by
    intro i j e
    have eq := congrArg Prod.fst e
    by_cases hi : i<96
    · by_cases hj : j<96
      · exact congrArg Fin.val (inj_grid ⟨i,hi⟩ ⟨j,hj⟩ e)
      · have lo := positive_grid ⟨i,hi⟩
        change 0 ≤ (rawPoint i).1 at lo
        have b : (rawPoint j).1 = -((j:ℤ)+1) := by simp [rawPoint,show ¬j<16 by omega,show ¬j<32 by omega,hj]
        omega
    · have b : (rawPoint i).1 = -((i:ℤ)+1) := by simp [rawPoint,show ¬i<16 by omega,show ¬i<32 by omega,hi]
      by_cases hj : j<96
      · have lo := positive_grid ⟨j,hj⟩
        change 0 ≤ (rawPoint j).1 at lo
        omega
      · have c : (rawPoint j).1 = -((j:ℤ)+1) := by simp [rawPoint,show ¬j<16 by omega,show ¬j<32 by omega,hj]
        omega

def decodeBoard (m : ℕ) := (support m).map pointCode
def maskPool : List ℕ := [0x11f0000,0x41f0000,0x47c0000,0x107c0000,0x3e080000,0x3e200000,0xf8200000,0xf8800000,0x100003070000,0x1000061c0000,0x100007030000,0x100007180000,0x10001f000000,0x1c0007000000,0x201f00000000,0x801f00000000,0x807c00000000,0x2007c00000000,0x201f000000000,0x7c00800000000,0x7c02000000000,0x801f000000000,0x807c000000000,0x1f002000000000,0x1f008000000000,0x2007c000000000,0x201f0000000000,0x7c008000000000,0x7c020000000000,0x8000000c1c0000,0x80000018700000,0x8000001c0c0000,0x8000001c600000,0x8000001f000000,0x8000007c000000,0x80080038200000,0x800c001c000000,0x801c0003000000,0x801c0018000000,0x801f0000000000,0xc000000e080000,0xc008000c080000,0xc0080018200000,0xe000001c000000,0xf0020008000000,0xf0080008000000,0x100600700000000,0x100c01c00000000,0x100e00300000000,0x100e01800000000,0x103e00000000000,0x401801c00000000,0x403007000000000,0x403800c00000000,0x403806000000000,0x403e00000000000,0x40f800000000000,0x607002000000000,0xc01c00800000000,0xe01800800000000,0xe03002000000000,0x1006007000000000,0x100c01c000000000,0x100e003000000000,0x100e018000000000,0x100f800000000000,0x103e000000000000,0x181c008000000000,0x3007002000000000,0x3806002000000000,0x380c008000000000,0x3e01000000000000,0x3e04000000000000,0x401801c000000000,0x4030070000000000,0x403800c000000000,0x4038060000000000,0x403e000000000000,0x40f8000000000000,0x6070020000000000,0xc01c008000000000,0xe018008000000000,0xe030020000000000,0xf804000000000000,0xf810000000000000,0x10000000030700000,0x10000000070300000,0x1000000007c000000,0x100400000e0800000,0x10060000070000000,0x10060070000000000,0x10070020020000000,0x100c01c0000000000,0x100e000000c000000,0x100e0000060000000,0x100e0030000000000,0x100e0180000000000,0x100f8000000000000,0x18000000038200000,0x18040000030200000,0x18040000060800000,0x18060020020000000,0x180c0080008000000,0x180c0080020000000,0x1c000000070000000,0x1e010000020000000,0x1e040000020000000,0x20300e00000000000,0x20603800000000000,0x20700600000000000,0x20703000000000000,0x21f00000000000000,0x80c03800000000000,0x8180e000000000000,0x81c01800000000000,0x81c0c000000000000,0x81f00000000000000,0x87c00000000000000,0xc3804000000000000,0x180e01000000000000,0x1c0c01000000000000,0x1c1804000000000000,0x20300e000000000000,0x206038000000000000,0x207006000000000000,0x207030000000000000,0x207c00000000000000,0x21f000000000000000,0x30e010000000000000,0x603804000000000000,0x703004000000000000,0x706010000000000000,0x7c0800000000000000,0x7c2000000000000000,0x80c038000000000000,0x80e010000080000000,0x8180e0000000000000,0x81c000000030000000,0x81c018000000000000,0x81c0c0000000000000,0x81f000000000000000,0xc000000000e0800000,0xc080000000c0800000,0xc0c010000080000000,0xc18040000020000000,0xc18040000080000000,0xf02000000080000000,0xf08000000080000000,0x1060700000000000000,0x10c1c00000000000000,0x10e0300000000000000,0x10e1800000000000000,0x13e0000000000000000,0x4181c00000000000000,0x4307000000000000000,0x4380c00000000000000,0x4386000000000000000,0x43e0000000000000000,0x4f80000000000000000,0x6702000000000000000,0xc1c0800000000000000,0xe180800000000000000,0xe302000000000000000,0x10607000000000000000,0x10c1c000000000000000,0x10e000000000c0000000,0x10e03000000000000000,0x10e18000000000000000,0x10f80000000000000000,0x18c08000000080000000,0x30702000000000000000,0x38602000000000000000,0x38c08000000000000000,0x3e100000000000000000,0x3e400000000000000000,0x400100000000f0000000,0x408000000000c0c00000,0x408000000000f0000000,0x4080c0000000c0000000,0x4081c000000080000000,0x40e000000000c0000000,0x600000000000e0800000,0xc0c08000000080000000,0xe00000000000e0000000,0xe0808000000080000000,0xf8000000000080000000,0xf8400000000000000000,0x1030e0000000000000000,0x106380000000000000000,0x107060000000000000000,0x107300000000000000000,0x11f000000000000000000,0x40c380000000000000000,0x418e00000000000000000,0x41c180000000000000000,0x41cc00000000000000000,0x41f000000000000000000,0x47c000000000000000000,0x638400000000000000000,0xc0e100000000000000000,0xe0c100000000000000000,0xe18400000000000000000,0x1030e00000000000000000,0x10608000000000c0000000,0x10700000000000c0000000,0x1070600000000000000000,0x107c000000000000000000,0x18e0000000000080000000,0x3038400000000000000000,0x3830400000000000000000,0x3860000000000080000000,0x3e08000000000000000000,0x3e20000000000000000000,0x40c08000000000c0000000,0xc0e0000000000080000000,0xe0c0000000000080000000,0xf820000000000000000000,0xf880000000000000000000,0x10307000000000000000000,0x1061c000000000000000000,0x10703000000000000000000,0x10718000000000000000000,0x11f00000000000000000000,0x30000000000000000000107,0x30700000000000000000001,0x40c1c000000000000000000,0x41870000000000000000000,0x41c0c000000000000000000,0x41c60000000000000000000,0x41f00000000000000000000,0x47c00000000000000000000,0x61c00000000000000000001,0x63820000000000000000000,0x70000000000000000000103,0x70300000000000000000001,0x71800000000000000000001,0x8000000000000000000003e,0x80000000000000000000c0e,0x80000000000000000000e0c,0xc000000000000000000041c,0xc080000000000000000000e,0xc0e08000000000000000000,0xc1c00000000000000000004,0xe080000000000000000000c,0xe0c08000000000000000000,0xe1820000000000000000000,0x103070000000000000000000,0x107030000000000000000000,0x107c00000000000000000000,0x180000000000000000000107,0x18200000000000000000000e,0x187000000000000000000004,0x18e080000000000000000000,0x1c0000000000000000000106,0x1c000000000000000000040c,0x1c0c00000000000000000004,0x1c6000000000000000000004,0x1f0000000000000000000001,0x1f0000000000000000000004,0x20000000000000000000003e,0x2000000000000000000000f8,0x200000000000000000000638,0x200000000000000000000e18,0x200000000000000000003038,0x200000000000000000003830,0x300000000000000000001070,0x302000000000000000000038,0x303820000000000000000000,0x307000000000000000000010,0x382000000000000000000006,0x382000000000000000000030,0x383020000000000000000000,0x386080000000000000000000,0x3e0800000000000000000000,0x3e2000000000000000000000,0x60000000000000000000041c,0x608000000000000000000038,0x700000000000000000000418,0x700000000000000000001030,0x703000000000000000000010,0x7c0000000000000000000004,0x7c0000000000000000000010,0x8000000000000000000000f8,0x8000000000000000000018e0,0x800000000000000000003860,0x80000000000000000000c0e0,0x80000000000000000000e0c0,0xc080000000000000000000e0,0xc0e080000000000000000000,0xe08000000000000000000018,0xe080000000000000000000c0,0xe0c080000000000000000000,0xf82000000000000000000000,0xf88000000000000000000000]
def stockMasks := maskPool.toFinset
def coreMask : ℕ := (2^64-1)*2^32
private theorem core_forward : ∀ i : Fin 64, rawRef (rawPoint (32+i.val)) ∧ central (rawPoint (32+i.val)) := by decide +kernel
private theorem core_backward : ∀ u v : Fin 8, ∀ e : Fin 2,
    let p : Point := (3*(u.val:ℤ)+e.val+1,3*(v.val:ℤ)+e.val+1)
    central p → 32 ≤ rankPoint p ∧ rankPoint p<96 ∧ rawPoint (rankPoint p)=p := by decide +kernel

private theorem coord_core (p : Point) : p∈core ↔ rawRef p ∧ central p := by
  rw [@core_iff ⟨20,by decide⟩ p,mem_frame_iff]
  dsimp [rawRef,central,corner,U,V,Phase]
  omega

private theorem core_bits (i : ℕ) : i∈support coreMask ↔ 32 ≤ i ∧ i < 96 := by
  by_cases h : i<96
  · exact (by decide +kernel : ∀ k : Fin 96, k.val∈support coreMask ↔ 32 ≤ k.val ∧ k.val < 96) ⟨i,h⟩
  · have z : coreMask < 2^i := lt_of_lt_of_le (by decide : coreMask<2^96) (Nat.pow_le_pow_right (by decide) (by omega))
    simp [mem_support,Nat.testBit_eq_false_of_lt z,h]

theorem grid_core : core=decodeBoard coreMask := by
  ext p
  rw [coord_core,decodeBoard,mem_map]
  constructor
  · rintro ⟨raw,cen⟩
    obtain ⟨x,y,rr,ne⟩ := raw
    have bc := cen
    dsimp [central,corner,U,V,Phase] at bc
    let u : Fin 8 := ⟨(p.1/3).toNat,by omega⟩
    let v : Fin 8 := ⟨(p.2/3).toNat,by omega⟩
    let e : Fin 2 := ⟨(p.1%3-1).toNat,by omega⟩
    have eq : ((3*(u.val:ℤ)+e.val+1,3*(v.val:ℤ)+e.val+1):Point)=p := by
      apply Prod.ext <;> dsimp [u,v,e] <;> omega
    have h := core_backward u v e
    dsimp only at h
    rw [eq] at h
    obtain ⟨lo,hi,r⟩ := h cen
    exact ⟨_,(core_bits _).mpr ⟨lo,hi⟩,r⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨lo,hi⟩ := (core_bits i).mp hi
    have e : 32+(i-32)=i := by omega
    change rawRef (rawPoint i) ∧ central (rawPoint i)
    simpa only [e] using core_forward (⟨i-32,by omega⟩ : Fin 64)

variable [refWidth : KnechtGeometry.FrameReference]

theorem grid_chamber (A B : Finset ℕ) (full : catalogue = stockMasks.image decodeBoard) (shape : profileBoard A B = decodeBoard m) :
    (chamber A B).card=maskCount stockMasks m := by
  rw [chamber,full,shape,maskCount]
  rw [←family_image pointCode]
  simp only [Finset.image_image,Function.comp_def,decodeBoard]
  rfl
end KnechtGeometry

namespace KnechtGeometry
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset
def poseIndexBits : Array ℕ := #[0x9349a4d269349a4d269335594c05dc9a4d269349a4d269349a4d269349966a34ca524d269349a4d269349a4d2693080bc863d1c0d7269349a4d269349a4d269302c4c5a248f4662e,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d167f3a64d269349a4d269349a4d269349a4d26863c9c1269349a4d269349a4d269349a4d26933d9c2da9349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d260f9749c421c0ca4d269349a4d269349a4d26050943416090401d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d267337a4d269349a4d269349a4d269349a4d26933157f269349a4d269349a4d269349a4d26582953c989349a4d269349a4d269349a4d262b224fe7537c9a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d1880c9a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4c633494c8f269349a4d269349a4d269349a4c291606c2e139349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349223269349a4d269349a4d269349a4d2693499b0d39349a4d269349a4d269349a4d269349a4cba56c9a4d269349a4d269349a4d269349a4c8e492124d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26823b24d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d26932dd58a29349a4d269349a4d269349a4d269301d22833cc9a4d269349a4d269349a4d2693014ce52230f24d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a39069349a4d269349a4d269349a4d269349a4d147d49a4d269349a4d269349a4d269349a4d26883d64d269349a4d269349a4d269349a4d269334993269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x93498022130130803618c9a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4ce46ec9a4d269349a4d269349a4d269349a4ccc61afa4d269349a4d269349a4d269349a4cb153a712f269349a4d269349a4d26934980657459f4e66e9349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269344df3269349a4d269349a4d269349a4d269349a00eb9349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349964a64da5a4d269349a4d269349a4d2693078b28a3e1c8db269349a4d269349a4d2693024485f258fc6a309349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x77b7e4d269349a4d269349a4d269349a4d268bbfdd5269349a4d269349a4d269349a4d26933ddc6dc9349a4d269349a4d269349a4d26934999ac25ec9a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d09,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x11994a2451dc9a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x7a49a4d269349a4d269349a4d269349a4cd768b224d269349a4d269349a4d269349a4d265c2ad43269349a4d269349a4d269349a4d262c23d04789349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d268f421dd269349a4d269349a4d269349a4d269347e14f09349a4d269349a4d269349a4d269349a470f,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x5749a4d269349a4d269349a4d269349a4c8d49a164d269349a4d269349a4d269349a4c623515091269349a4d269349a4d269349a4c281687030149349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d268d40e4d269349a4d269349a4d269349a4d269349625269349a4d269349a4d269349a4d2693499b2d49349a4d269349a4d269349a4d269349a4cb9,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x542764d269349a4d269349a4d2693498aa68461f8e9269349a4d269349a4d26934983a2b3093482379349a4d269349a4d2693498100d138642a1107c9a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269346605269349a4d269349a4d269349a4d2693499f0e59349a4d269349a4d269349a4d269349a4cce6249a4d269349a4d269349a4d269349a4cb4,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x3d9c4d9269349a4d269349a4d2693000185c250f8682f9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d2693499c4db9349a4d269349a4d269349a4d269349996c15e49a4d269349a4d269349a4d26934995ea44d2564d269349a4d269349a4d26930084488,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d268abf64d269349a4d269349a4d269349a4d26933edcf26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d26934996aa94fc9a4d269349a4d269349a4d26934980c90401da4d269349a4d269349a4d269349808662790c73269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d1b82c9a4d269349a4d269349a4d269349a4d2690c364d269349a4d269349a4d269349a4d26933f1d1269349a4d269349a4d269349a4d26934999ec6,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x409de4d269349a4d269349a4d2693498545b2811075269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269042de3269349a4d269349a4d269349a4d2693359a0c79349a4d269349a4d269349a4d26934996caa5049a4d269349a4d269349a4d2693498c887,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a3b0776c9a4d269349a4d269349a4d269349a4d22873ce4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d26]
def poseIndex (i : ℕ) := ((poseIndexBits[i/64]?.getD 0) >>> ((i%64)*9)) &&& 511
def reverseIndexBits : Array ℕ := #[0x5daa2e0023966fbc6db4d13391c4b85d9a2d0011324b75d8a2c00080f267920c7126881090f0051265dd6ffa414bc0161375ee92180e26612590e80d26512490d80c26412390c12290b121910a310061275de9113aab6139ab514cda424bda32,0x14592e4ca5eba3f0133a770cc7eb5e14492d4c95eaa3e0121434c85e9a3d01181f277930399b506fec8127882091f4bb5dc015136a30c700045ed70f4cc14793181e2763986fdc6fb4f13591e4ba5dba2f00381d2753976fcc6eb4e13491d4b9,0x1654ea60ba5f03329884071f3bac91b719400255fd4dc157a5183f2973b971ec90b7093f4db5fc156a500243b871dc8fb6f15593e4da5fba4f0231544d95faa4e02282f2873a9b6070e28883092f4cb5ec146a40c8001482e2863a870dc7fb5f,0x62e067a92b92a823eb51d96161e0463da73fcc2056cb175063f761cd32ca50c62d066b91a811779604fc61da7104505563e1764fb61ca700448512a9730ca20368502a83ca72fca1b8195060d4eca610353c972eca0b8016694f4eb60ca60034,0x8622ba741cc4ba3cb3752763cd53fdbb487397218862f068a933ec51e8612b93db740cc3ba2057cb2751640762cd43fcbb32cb87297118750d]
def reverseIndex (i : ℕ) := ((reverseIndexBits[i/64]?.getD 0) >>> ((i%64)*12)) &&& 4095

def poseAt (i : ℕ) : LocalPose := ((⟨(i/(2*17*17))%6,by omega⟩,decide (i/(17*17)%2=1)),⟨(i/17)%17,by omega⟩,⟨i%17,by omega⟩)
def codePose (v : LocalPose) := ((2*v.1.1.val + v.1.2.toNat)*17+v.2.1.val)*17+v.2.2.val
def tileAt (i : ℕ) := (maskPool[i]?).getD 0
def geomForward (i : ℕ) : Bool := let p := poseAt i; let j := poseIndex i
  if j < 294 then decide (localTile p = decodeBoard (tileAt j)) else decide (¬legalLocal p)
def geomReverse (j : ℕ) : Bool := let p := poseAt (reverseIndex j)
  decide (legalLocal p ∧ localTile p = decodeBoard (tileAt j))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem pose_code : ∀ p : LocalPose, poseAt (codePose p)=p := by decide +kernel

def verifyRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _,0 => true
  | base,k+1 => f (base+k) && verifyRange f base k

theorem range_result (f : ℕ → Bool) (a k : ℕ) (h : verifyRange f a k = true) :
    ∀ i, a ≤ i → i<a+k → f i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨last,first⟩ := Bool.and_eq_true_iff.mp h
    intro i lo hi
    by_cases e : i=a+k
    · simpa only [e] using last
    · exact ih first i lo (by omega)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward0 : verifyRange geomForward 0 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward144 : verifyRange geomForward 144 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward288 : verifyRange geomForward 288 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward432 : verifyRange geomForward 432 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward576 : verifyRange geomForward 576 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward720 : verifyRange geomForward 720 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward864 : verifyRange geomForward 864 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward1008 : verifyRange geomForward 1008 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward1152 : verifyRange geomForward 1152 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward1296 : verifyRange geomForward 1296 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward1440 : verifyRange geomForward 1440 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward1584 : verifyRange geomForward 1584 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward1728 : verifyRange geomForward 1728 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward1872 : verifyRange geomForward 1872 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward2016 : verifyRange geomForward 2016 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward2160 : verifyRange geomForward 2160 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward2304 : verifyRange geomForward 2304 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward2448 : verifyRange geomForward 2448 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward2592 : verifyRange geomForward 2592 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward2736 : verifyRange geomForward 2736 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward2880 : verifyRange geomForward 2880 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward3024 : verifyRange geomForward 3024 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward3168 : verifyRange geomForward 3168 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward3312 : verifyRange geomForward 3312 144 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem forward3456 : verifyRange geomForward 3456 12 = true := by decide +kernel
private theorem forward (i : ℕ) (h : i<3468) : geomForward i = true := by
  by_cases h1 : i < 144
  · exact range_result _ 0 144 forward0 i (by omega) (by omega)
  by_cases h2 : i < 288
  · exact range_result _ 144 144 forward144 i (by omega) (by omega)
  by_cases h3 : i < 432
  · exact range_result _ 288 144 forward288 i (by omega) (by omega)
  by_cases h4 : i < 576
  · exact range_result _ 432 144 forward432 i (by omega) (by omega)
  by_cases h5 : i < 720
  · exact range_result _ 576 144 forward576 i (by omega) (by omega)
  by_cases h6 : i < 864
  · exact range_result _ 720 144 forward720 i (by omega) (by omega)
  by_cases h7 : i < 1008
  · exact range_result _ 864 144 forward864 i (by omega) (by omega)
  by_cases h8 : i < 1152
  · exact range_result _ 1008 144 forward1008 i (by omega) (by omega)
  by_cases h9 : i < 1296
  · exact range_result _ 1152 144 forward1152 i (by omega) (by omega)
  by_cases h10 : i < 1440
  · exact range_result _ 1296 144 forward1296 i (by omega) (by omega)
  by_cases h11 : i < 1584
  · exact range_result _ 1440 144 forward1440 i (by omega) (by omega)
  by_cases h12 : i < 1728
  · exact range_result _ 1584 144 forward1584 i (by omega) (by omega)
  by_cases h13 : i < 1872
  · exact range_result _ 1728 144 forward1728 i (by omega) (by omega)
  by_cases h14 : i < 2016
  · exact range_result _ 1872 144 forward1872 i (by omega) (by omega)
  by_cases h15 : i < 2160
  · exact range_result _ 2016 144 forward2016 i (by omega) (by omega)
  by_cases h16 : i < 2304
  · exact range_result _ 2160 144 forward2160 i (by omega) (by omega)
  by_cases h17 : i < 2448
  · exact range_result _ 2304 144 forward2304 i (by omega) (by omega)
  by_cases h18 : i < 2592
  · exact range_result _ 2448 144 forward2448 i (by omega) (by omega)
  by_cases h19 : i < 2736
  · exact range_result _ 2592 144 forward2592 i (by omega) (by omega)
  by_cases h20 : i < 2880
  · exact range_result _ 2736 144 forward2736 i (by omega) (by omega)
  by_cases h21 : i < 3024
  · exact range_result _ 2880 144 forward2880 i (by omega) (by omega)
  by_cases h22 : i < 3168
  · exact range_result _ 3024 144 forward3024 i (by omega) (by omega)
  by_cases h23 : i < 3312
  · exact range_result _ 3168 144 forward3168 i (by omega) (by omega)
  by_cases h24 : i < 3456
  · exact range_result _ 3312 144 forward3312 i (by omega) (by omega)
  exact range_result _ 3456 12 forward3456 i (by omega) (by omega)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem reverse0 : verifyRange geomReverse 0 48 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem reverse48 : verifyRange geomReverse 48 48 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem reverse96 : verifyRange geomReverse 96 48 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem reverse144 : verifyRange geomReverse 144 48 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem reverse192 : verifyRange geomReverse 192 48 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem reverse240 : verifyRange geomReverse 240 48 = true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem reverse288 : verifyRange geomReverse 288 6 = true := by decide +kernel
private theorem reverse (i : ℕ) (h : i<294) : geomReverse i = true := by
  by_cases h1 : i < 48
  · exact range_result _ 0 48 reverse0 i (by omega) (by omega)
  by_cases h2 : i < 96
  · exact range_result _ 48 48 reverse48 i (by omega) (by omega)
  by_cases h3 : i < 144
  · exact range_result _ 96 48 reverse96 i (by omega) (by omega)
  by_cases h4 : i < 192
  · exact range_result _ 144 48 reverse144 i (by omega) (by omega)
  by_cases h5 : i < 240
  · exact range_result _ 192 48 reverse192 i (by omega) (by omega)
  by_cases h6 : i < 288
  · exact range_result _ 240 48 reverse240 i (by omega) (by omega)
  exact range_result _ 288 6 reverse288 i (by omega) (by omega)

private theorem lengthPool : maskPool.length = 294 := by decide +kernel

variable [refWidth : KnechtGeometry.FrameReference]

set_option maxRecDepth 3000 in
theorem grid_stock : catalogue = stockMasks.image decodeBoard := by
  rw [←local_inventory]
  ext t
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have good := (mem_filter.mp hp).2
    have small : codePose p < 3468 := by
      obtain ⟨⟨⟨r,hr⟩,f⟩,⟨a,ha⟩,⟨b,hb⟩⟩ := p
      cases f <;> dsimp [codePose] <;> omega
    have hf := forward (codePose p) small
    simp only [geomForward,pose_code] at hf
    split at hf
    · rename_i bound
      have mem : tileAt (poseIndex (codePose p)) ∈ maskPool := by
        have bl : poseIndex (codePose p) < maskPool.length := by rw [lengthPool]; exact bound
        simpa only [tileAt,List.getElem?_eq_getElem bl,Option.getD_some] using (List.getElem_mem bl)
      exact mem_image.mpr ⟨_,List.mem_toFinset.mpr mem,(of_decide_eq_true hf).symm⟩
    · exact (of_decide_eq_true hf good).elim
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm)
    have hbound : j<294 := by rwa [lengthPool] at hj
    have hr : legalLocal (poseAt (reverseIndex j)) ∧ _ := of_decide_eq_true (reverse j hbound)
    have eq : tileAt j=m := by simpa [tileAt,hj] using ej
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hr.1⟩,hr.2.trans (congrArg _ eq)⟩
end KnechtGeometry

namespace KnechtGeometry
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset

def vertexBoard (A B : Finset ℕ) : Finset ℕ := support coreMask ∪ (A ∪ ((range 16) \ B).image (·+16))

theorem chamber_coords {A B : Finset ℕ} (hA : A ⊆ range 16) :
    profileBoard A B = decodeBoard (encode (vertexBoard A B)) := by
  rw [profileBoard,decodeBoard,support_encode,vertexBoard,map_union,map_union,grid_core]
  congr 1
  apply congrArg₂ (· ∪ ·)
  · rw [map_eq_image]
    apply image_congr
    intro j hj
    have e := mem_range.mp (hA hj)
    change localPlot j = rawPoint j
    simp [rawPoint,e]
  · rw [map_eq_image,Finset.image_image]
    apply image_congr
    intro j hj
    have e := mem_range.mp (mem_sdiff.mp hj).1
    change rightPoint j = rawPoint (j+16)
    simp [rawPoint,show ¬j+16<16 by omega,show j+16<32 by omega]

variable [refWidth : KnechtGeometry.FrameReference]

theorem chamber_bitcount (A B : PortMask) (pool : catalogue = stockMasks.image decodeBoard) :
    (chamber A.val B.val).card = maskCount stockMasks (encode (vertexBoard A.val B.val)) :=
  grid_chamber _ _ pool (chamber_coords (mem_powerset.mp A.property))

end KnechtGeometry

namespace ShortSphinx
open KnechtSphinx
def L (i : Fin 49) : State := (#[0, 6, 8, 25, 29, 31, 37, 41, 45, 48, 51, 64, 65, 69, 97, 101, 105, 120, 124, 128, 135, 138, 140, 144, 158, 167, 181, 209, 233, 237, 239, 241, 242, 246, 249, 258, 268, 274, 280, 285, 291, 303, 315, 330, 333, 335, 337, 339, 342] : Array State)[i.val]?.getD 0
def R (i : Fin 90) : State := (#[0, 6, 8, 11, 14, 24, 25, 28, 29, 31, 33, 41, 44, 45, 48, 51, 56, 64, 65, 69, 74, 90, 91, 97, 101, 105, 107, 109, 110, 113, 116, 119, 120, 124, 128, 135, 138, 140, 144, 154, 156, 158, 163, 167, 170, 173, 175, 179, 181, 183, 184, 190, 191, 205, 207, 209, 217, 222, 225, 227, 237, 239, 241, 246, 249, 252, 254, 258, 264, 268, 278, 280, 282, 285, 288, 295, 300, 303, 306, 308, 319, 325, 329, 330, 333, 335, 337, 339, 341, 342] : Array State)[i.val]?.getD 0
def lMask (i : Fin 49) : ℕ := mask (L i)
def rMask (j : Fin 90) : ℕ := mask (R j)
def weights : List ((Fin 49 × Fin 90) × ℕ) := [((0,14),6), ((0,40),6), ((0,44),6), ((0,61),5), ((0,64),5), ((0,71),8), ((0,77),8), ((0,83),8), ((1,35),1), ((2,0),10), ((2,16),3), ((2,34),3), ((2,36),4), ((5,6),5), ((5,19),3), ((6,6),4), ((6,19),3), ((8,6),12), ((8,19),5), ((8,69),2), ((8,73),2), ((8,87),2), ((9,8),5), ((10,5),4), ((10,13),8), ((10,18),8), ((10,23),1), ((10,48),6), ((10,50),5), ((11,14),7), ((11,24),3), ((11,40),4), ((11,44),4), ((12,6),12), ((12,19),8), ((12,69),1), ((12,73),1), ((12,87),1), ((13,33),1), ((13,41),3), ((14,1),1), ((15,8),3), ((17,2),3), ((17,43),2), ((18,9),1), ((19,14),9), ((19,24),5), ((19,40),4), ((19,44),4), ((20,5),3), ((20,13),5), ((20,18),5), ((20,50),3), ((21,14),3), ((21,40),3), ((21,44),3), ((21,61),3), ((21,64),3), ((21,71),5), ((21,77),5), ((21,83),5), ((22,84),1), ((23,63),1), ((23,89),1), ((24,13),1), ((24,18),1), ((24,48),1), ((25,0),7), ((25,16),3), ((25,34),3), ((25,36),2), ((26,6),7), ((26,19),5), ((26,69),1), ((26,73),1), ((26,87),1), ((27,13),1), ((27,18),1), ((27,48),1), ((30,11),1), ((31,13),1), ((31,18),1), ((31,48),1), ((33,0),4), ((33,16),3), ((33,17),8), ((33,34),16), ((34,11),1), ((36,25),1), ((38,11),1), ((41,11),1), ((43,11),1), ((44,13),1), ((44,18),1), ((44,48),1), ((47,35),3), ((48,0),4), ((48,16),3), ((48,17),5), ((48,34),11)]
def W (i : Fin 49) (j : Fin 90) : ℕ := (weights.lookup (i,j)).getD 0
def nxt (i : Fin 3) : Fin 3 := ⟨(i.val+1)%3,by omega⟩
def tr (k : ℕ) : ℤ := ∑ p : Fin 3 → Fin 49 × Fin 90,
  (∏ i, (W (p i).1 (p i).2 : ℤ)) *
  (∏ i, walk k (L (p i).1) (R (p (nxt i)).2))
end ShortSphinx

namespace KnechtGeometry
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset

def starts : List ℕ := [0, 12, 15, 192, 204, 207, 231, 240, 252, 255, 263, 455, 483, 503, 3087, 3279, 3327, 3855, 4047, 4095, 4208, 4220, 4223, 4471, 6399, 7295, 8063, 14463, 49383, 49392, 49404, 49407, 49635, 49655, 50424, 52479, 53247, 57543, 57564, 57592, 57795, 58584, 59391, 61680, 61692, 61695, 61943, 64767, 65535]
def finishes : List ℕ := [0, 12, 15, 24, 29, 63, 192, 197, 204, 207, 225, 240, 249, 252, 255, 263, 287, 455, 483, 503, 1037, 1593, 1596, 3087, 3279, 3327, 3597, 3609, 3612, 3789, 3832, 3837, 3855, 4047, 4095, 4208, 4220, 4223, 4471, 6384, 6396, 6399, 6647, 7295, 7416, 7421, 7679, 7805, 8063, 12345, 12348, 14385, 14388, 14448, 14460, 14463, 14711, 15480, 15485, 15743, 49392, 49404, 49407, 49655, 50424, 50429, 50687, 52479, 52989, 53247, 57552, 57564, 57567, 57592, 57597, 57815, 57855, 58584, 58589, 58847, 60639, 61149, 61407, 61680, 61692, 61695, 61943, 64767, 65277, 65535]

private def liveEnds : ℕ → State → List State
  | 0,s => [s]
  | k+1,s => (neighbors s).flatMap (liveEnds k)
private theorem mem_liveEnds (k : ℕ) (s t : State) : t∈paths k s ↔ t∈liveEnds k s := by
  induction k generalizing s with
  | zero => simp [paths,liveEnds]
  | succ k ih => simp only [paths,liveEnds,Multiset.mem_bind,Multiset.mem_coe,List.mem_flatMap,ih]

private def liveTest (s : State) : Bool :=
  (liveEnds 3 s).all (fun t => decide (mask s ∈ starts ∧ mask t ∈ finishes))
private theorem checkedLive : ∀ s : State, liveTest s=true := by decide +kernel

set_option maxRecDepth 4000 in
theorem three_live (s t : State) (h : t∈paths 3 s) : mask s∈starts ∧ mask t∈finishes :=
  of_decide_eq_true (List.all_eq_true.mp (checkedLive s) t ((mem_liveEnds ..).mp h))
end KnechtGeometry

namespace KnechtGeometry
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset

private theorem path_time (a b : ℕ) (s : State) :
    paths (a+b) s=(paths a s).bind (paths b) := by
  induction a generalizing s with
  | zero => simp [paths]
  | succ a ih => simp only [Nat.succ_add,paths,Multiset.bind_assoc,ih]

set_option maxRecDepth 4000 in
private theorem paths_route {k : ℕ} {s t : State} : (routes k (mask s) (mask t)).Nonempty ↔ t∈paths k s := by
  have count (k : ℕ) (s : State) : (walk k s t : ℤ) = ((paths k s).count t : ℤ) := by
    induction k generalizing s with
    | zero => by_cases h:s=t <;> simp [walk,paths,h,Ne.symm,eq_comm]
    | succ k ih =>
      change ((advance^[k+1]) (fun u => if u=t then 1 else 0)) s = _
      rw [Function.iterate_succ_apply',advance,paths,Multiset.count_bind]
      rw [Nat.cast_multiset_sum,Multiset.map_map]
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro i _
      exact ih i
  have eq := (route_walk k s t).trans ((physical_agrees k s t).trans (count k s))
  have hn : (routes k (mask s) (mask t)).card=(paths k s).count t := by exact_mod_cast eq
  rw [←card_pos,hn,Multiset.count_pos]

set_option maxRecDepth 4000 in
theorem live_if_path {k : ℕ} (hk : 3≤k) {s : State} {y : ℕ}
    (hy : (routes k (mask s) y).Nonempty) : mask s ∈ starts ∧ y∈finishes := by
  obtain ⟨xs,hxs⟩ := hy
  obtain ⟨t,rfl⟩ := endpoint_state _ _ hxs
  have h := paths_route.mp ⟨xs,hxs⟩
  constructor
  · rw [show k=3+(k-3) by omega,path_time,Multiset.mem_bind] at h
    obtain ⟨v,hv,_⟩ := h
    exact (three_live s v hv).1
  · rw [show k=(k-3)+3 by omega,path_time,Multiset.mem_bind] at h
    obtain ⟨v,_,hv⟩ := h
    exact (three_live v t hv).2
end KnechtGeometry

namespace KnechtGeometry
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset ShortSphinx
abbrev CellPair := Fin 49 × Fin 90

private theorem boundedMask {x : ℕ} (h : x<65536) : support x ⊆ range 16 := by
  intro j hj
  apply mem_range.mpr
  by_contra! hi
  have lo := Nat.ge_two_pow_of_testBit (mem_support.mp hj)
  have hh : (2:ℕ)^16 ≤ 2^j := Nat.pow_le_pow_right (by decide) hi
  omega

set_option maxRecDepth 4000 in
theorem lbound : ∀ i : Fin 49, lMask i < 65536 := by decide +kernel
set_option maxRecDepth 4000 in
theorem rbound : ∀ i : Fin 90, rMask i < 65536 := by decide +kernel

def labelAt (v : CellPair) : PortPair :=
  (⟨support (lMask v.1),mem_powerset.mpr (boundedMask (lbound _))⟩,
   ⟨support (rMask v.2),mem_powerset.mpr (boundedMask (rbound _))⟩)

theorem encode_support' (x : ℕ) : encode (support x)=x := support_inj (support_encode _)

private theorem lInj : Function.Injective lMask := by
  have h : ∀ i j : Fin 49, lMask i = lMask j → i=j := by decide +kernel
  exact fun _ _ => h _ _
set_option maxRecDepth 6000 in
private theorem rInj : Function.Injective rMask := by
  have h : ∀ i j : Fin 90, rMask i = rMask j → i=j := by decide +kernel
  exact fun _ _ => h _ _

theorem label_inj : Function.Injective labelAt := by
  intro v w h
  exact Prod.ext (lInj (support_inj (congrArg (fun z : PortPair => z.1.val) h)))
    (rInj (support_inj (congrArg (fun z : PortPair => z.2.val) h)))

def assign (x : Fin 3 → CellPair) : Profile := fun i => labelAt (x i)
theorem assign_inj : Function.Injective assign := by
  intro f g e
  exact funext fun i => label_inj (congrFun e i)

set_option maxRecDepth 6000 in
theorem stock_card : ∀ q ∈ stockMasks, (support q).card=6 := by decide +kernel

theorem six_area {b : ℕ} (h : maskCount stockMasks b≠0) : 6 ∣ (support b).card := by
  obtain ⟨s,hs⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨sub,ub,pw⟩ := mem_family.mp hs
  have all (x) (hx:x∈s) : x.card = 6 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (sub hx)
    exact stock_card v hv
  rw [←ub,card_biUnion (show (↑s : Set _).PairwiseDisjoint id from fun a ha b hb hn => pw a ha b hb hn)]
  simpa only [id_eq] using Finset.dvd_sum (fun x hx => by rw [all x hx])

def concreteBoard (v : CellPair) : ℕ := encode (vertexBoard (support (lMask v.1)) (support (rMask v.2)))
variable [refWidth : KnechtGeometry.FrameReference]

theorem chamber_concrete (v : CellPair) (pool : catalogue=stockMasks.image decodeBoard) :
    (chamber (labelAt v).1.val (labelAt v).2.val).card=maskCount stockMasks (concreteBoard v) :=
  chamber_bitcount _ _ pool
end KnechtGeometry

namespace KnechtGeometry
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset ShortSphinx

def rawBoard (v : CellPair) : ℕ := coreMask ||| (lMask v.1 ||| (2^16*(65535 ^^^ rMask v.2)))
private theorem smallRange : support 65535=range 16 := by decide +kernel

private theorem shift_sixteen (m : ℕ) : support (2^16*m)=(support m).image (·+16) := by
  ext i
  simp only [mem_support,mem_image,Nat.testBit_two_pow_mul,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨le,h⟩
    exact ⟨i-16,h,by omega⟩
  · rintro ⟨a,h,rfl⟩
    exact ⟨by omega,by simpa using h⟩

set_option maxRecDepth 5000 in
theorem concrete_raw (v : CellPair) : concreteBoard v=rawBoard v := by
  apply support_inj
  have sub : support (rMask v.2)⊆support 65535 := by
    rw [smallRange]
    exact mem_powerset.mp (labelAt v).2.property
  rw [concreteBoard,support_encode,rawBoard,support_or,support_or,shift_sixteen,
    erase_mask (subset_mask.mp sub),smallRange]
  rfl

theorem board_card (v : CellPair) : (support (rawBoard v)).card=
    64+((support (lMask v.1)).card+(16-(support (rMask v.2)).card)) := by
  rw [←concrete_raw,concreteBoard,support_encode,vertexBoard]
  let A:=support (lMask v.1)
  let B:=support (rMask v.2)
  have hA : A ⊆ range 16 := mem_powerset.mp (labelAt v).1.property
  have hB : B ⊆ range 16 := mem_powerset.mp (labelAt v).2.property
  have hcore : ∀ j∈support coreMask, 32≤j := by decide +kernel
  have c0 : (support coreMask).card=64 := by decide +kernel
  change (support coreMask ∪ (A ∪ ((range 16) \ B).image (·+16))).card=_
  rw [card_union_of_disjoint,card_union_of_disjoint,card_image_of_injective _ (add_left_injective 16),card_sdiff_of_subset hB,card_range,c0]
  · exact Finset.disjoint_left.mpr fun i hi hj => by
      obtain ⟨y,_,rfl⟩ := mem_image.mp hj
      have := mem_range.mp (hA hi)
      omega
  · exact Finset.disjoint_left.mpr fun i hi hj => by
      have := hcore i hi
      rcases mem_union.mp hj with h|h
      · have := mem_range.mp (hA h); omega
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        have := mem_range.mp (mem_sdiff.mp hy).1
        omega

end KnechtGeometry

namespace KnechtGeometry
theorem joinCoverage {P : ℕ → Prop} {a b c : ℕ} (first : ∀ i, a ≤ i → i < b → P i) (last : ∀ i, b ≤ i → i < c → P i) :
    ∀ i, a ≤ i → i < c → P i := fun i lo hi => if m:i<b then first i lo m else last i (by omega) hi
end KnechtGeometry

namespace Knechttrim
open KnechtGeometry SphinxSeed SphinxSeed.BitStream Finset
def smallCode (i : ℕ) := let j:=i/32; let q:ℕ:=(if j<3 then (if j<1 then 0x1073f7fffffff7f0000000001073eff100000000000000001073e7f7fe3ff000000000001073e7f3fe7ff000000000001073e1f0fe1ff000000000000ffffffffe3ffe00000000000ffffff7fe3fff00000000000ffffff7fe3ffe08000000000ffffff3fe7fff00000000000fffeff07e03f800000000000fffeff03e07f800000000000f0ffffffeffff800000000001fffffffffff7fff000000001fffffffffff7000000000001fffffffffff6080000000001ffeff1fe0ff0000000000001ffe3f07e03f0000000000000fffffffffffffff000000000ffffffffffff000000000000fffffffffffe080000000000fffff1fe0ff0000000000000ffeff1fe0ff8000000000000f3e7f3fe7ff000000000000043e3f07e03f000000000000012e7f07e03f000000000000010fdfffffff000000000000010e5f3fe7ff00000000000000e3f77fe3ffe0800000000000e1ff7fe3ffe08000000000007e3f07e03f00000000000000207f0fe1ff0000000000000000ff1fe0ff00000000 else (if j<2 then 0xfffffe000000008000000000383f7fffffffff3f00000000383f7fffffffff00000000001f7fffffffffffff3f0000001f7fffffffffffff000000001f7fffffffffffc0000000001f7fffffffeffff8f00000001f7fffff7fe3ff00000000001f7fffff3fe7ff00000000001f7fffff1fe0fff0000000001f7fffff1fe0ffe0800000001f7ffff000000000000000001f7ffeff7fe3ff80000000001f7ffe7f3fe7ffc0000000001f7f7e3f07e03f00000000001f7f7e3f03e07f00000000001177ffff7fe3ffe080000000107fffffffffff0000000000107fffff7fe3ffe0800000001070ffffffefffe8800000001070e1ffffffffc0000000001070e07f3fe7ffc0000000000fffffffffffffff3f0000000fffffffffffffff000000000fffffff1fe0fff0000000000147bf00e01f00f0000000000117feff1fe0ff000000000001079fffffffff000000000001073fffffffff3f3f00000001073fffffffff3f0000000001073fffffffff000000000001073f7fffffff7f3f0000 else 0x71f3f7fffffffff00000001071f3f7e7f3fe7ff00000001071f3f5e0f07e03f0000000101f7ffffffffeffff800000001177fffffffffffc000000001177fffff7fe3ff0000000001177fff00e01f00c000000001177ffeff7fe3ff8000000001177ffe7f3fe7ffc000000001173ffeff1fe0ff000000000107fffe9f0fe1ff8000000001075fffffffffffffff000001075ffffffffffff000000001075fffffffefffe880000001075fffff07e03ff000000001071fffff7fe3ff7000000001071fffff3fe7ff7000000001071f7fffffffff3f00000001071f7fffffffff3b20000001071f7fffffffff0000000001071f7e7f3fe7ff0000000001071f7e1f0fe1ff0000000000ffffffffffffffffff000000fffffffffffffff000000000ffffffffffffffe080000000ffffffffffeffff800000000ffffffffffefffe880000000ffffff00e01f00f000000000ffffff00e01f00e080000000fffffeff1fe0ff8000000000fffffeff0fe1ff8000000000fffffe3f00000080000000)) else (if j<5 then (if j<4 then 0x177fffffff3fe7fff0000001177ffffeff07e03f80000001177ffffeff03e07f80000001107fffffffffeffff80000000ffffffffffffffffff000000fffffffffffffffff3300000fffffffffffffffff0f00000ffffffffffffffffef800000ffffffffffffffff30000000ffffffffffffffff03000000fffffffffffffffef8f00000fffffffffffffffe70000000fffffffffffffff3e0800000fffffffffffffff0f0300000fffffffffffefffe00001070fffffffffffefff380001070fffffffff7fe3ffe08000000f1f7fffffffeffff800000007ffffffff7fe3ffe0800001075fffffffffffffff3f0001071f7fffffffffffffff0001071f7ffffffffffff0000001071f7fffffffffffe0800001071f7fffffffeffff8000001071f7fffffffefffe8800001071f7fffff1fe0ff00000001071f7fffff0fe1ff00000001071f7ffeff1fe0ff80000001071f7ffeff0fe1ff80000001071f7f7e3f00e01f00000001071f7f3e1f0fe1ff00000001071f3f7fffffffff3f000001 else 0x7fffffffffffeffff800001f7fffffffffffefffe880001f7fffffffffffefff380000107fffffffff7fe3fff0f0001f7ffffffeff1fe0ff8000001f7ffffffeff0fe1ff8000001f7fffbf7fffffefff0800001f387fffffffffefffe0000000387fffffffffefff380000001f7ffffffffffffffff000001f7fffffffffffffff3f01071f7fffffffffffffff0f00001f7fffffffffffffff0001071f7ffffffffffffffef800001f7fffffffffffffc00001071f7fffffffffefffe000000f1f7fffffffffefff3800000f1f7fffffffffe3ffe00000001f7fffffff7fe3fff00000001f7fffffff7fe3ffe08000001f7fffffff3fe7ff000001071f7fffffff1fe0fff00001071f7ffffeffffffff800000001f7ffffeff7fe3ff800001071f7ffffeff07e03f800000001f7ffffe7f3fe7ffc00001071f7fff7e3f07e03f000001071f7fff7e3f03e07f000001071f7f07bfff7fe3ff00000107177fffffffffe3ffe0000001177fffffff7fe3fff0000001177fffffff7fe3ffe0800001) else (if j<6 then 0xfcffffff00e01f00f0000000fcffffff00e01f00e0800000fcfffffe3f00000080000000fcfffffe0000000080000000fcffff3e7f3fe7ff00000000fcffbf7fffffffff00000000fcffbf7eff10000000000000fcffbf7e7f3fe7ff00000000fcff9fffff07e03f00000000fcff9ffe7f3fe7ff00000000f7ffffffffffefff38000001f7ffffffff7fe3ff00000001f7ffffffff3fe7ff00000001f0ffffffffffffff00000000c1f7ffffffffefff38000000c1f7ffffff3fe7ff000000007fffffffffffffffffff001f7ffffffffffffffffff0001c7fffffffffffffffff33001c7fffffffffffffffff0f001c7ffffffffffffffffee0001f7ffffffffffffffff030001c7ffffffffffffffff000001f7fffffffffffffffef8f001c7fffffffffffffffe700001c7fffffffffffffffe380001c7fffffffffffffffe080001f7fffffffffffffff3f0f001f7fffffffffffffff3300001f7fffffffffffffff0f00001f7fffffffffffffff0e08001f7fffffffffffeffff8000117 else 0xffffffffffffffffc0000000ffffffffffffeffff8000107ffffffffffffeffff800000fffffffffffffefffe000f0ffffffffffffffefffe0000fffffffffffffffefffe00000fcffffffffffffefffe0000000ffffffffffffefff3800f0ffffffffffffffefff38000fffffffffffffffefff380000fcffffffffffffefff38000000ffffffffffffefff1820f0ffffffffffff7fe3ffe08000ffffffffffff7fe3ff00000fffffffffffff7fe3ff000000fcffffffffff7fe3ff00000000ffffffffff3fe7ff00000fffffffffffff3fe7ff000000fcffffffffff3fe7ff00000000fffffffeff7fe3ff80000000ffffff7e3f00000000000000ffffff7e0000000000000000ffffff3e7f1fe0ff000000ffffffff000000000000000000ffffbffe0000000000000000ffffbf7e7f3fe7ff00000107fef8e08000000000c0000000))); (q >>> (96*(i%32))) &&& 0xffffffffffffffffffffffff
def rootKey (i : ℕ) := let j:=i/32; let q:ℕ:=(if j<23 then (if j<11 then (if j<5 then (if j<2 then (if j<1 then 0x102c0f001021f7f0102107c01020fff01020c0f010201e3010201c7010200fc010200e7010200cf010200000000fcff0000f0f00000e7ff0000e4d80000e1c30000e0f80000e0dc0000e0c70000cfff0000c4f80000c1e30000c0fc0000c0e7000011770000107f00000f0f00000ccf000001f7000000ff000000c00000000c else 0xf00000f0e08ffff0e08f0fc0e08c1f70e08c0ff0e08387f0e081c7f0e0818ff0e0810700e080fcf0e080cff0e0801070e0800f00e0800cc0e08000f0300f1f70300f0ff0300ccff0300c0f003001f7f0300107c03000fff03000c0f030001e3030001c7030000fc030000e7030000cf030000000102f1f70102f0ff0102ccff) else (if j<3 then 0xf03e7ff0f03e4d80f03e1c30f03e0f80f03e0dc0f03e0c70f03cfff0f03c4f80f03c1e30f03c0fc0f03c0e70f0311770f03107f0f030f0f0f030ccf0f0301f70f0300ff0f0300c00f03000c0f00ffff0f00f0fc0f00c1f70f00c0ff0f00387f0f001c7f0f0018ff0f0010700f000fcf0f000cff0f0001070f0000f00f0000cc else (if j<4 then 0x112200cc1122000f1020f1f71020f0ff1020ccff1020c0f010201f7f1020107c10200fff10200c0f102001e3102001c7102000fc102000e7102000cf102000000f0ff1f70f0ff0ff0f0fccff0f0fc0f00f0f1f7f0f0f107c0f0f0fff0f0f0c0f0f0f01e30f0f01c70f0f00fc0f0f00e70f0f00cf0f0f00000f03fcff0f03f0f0 else 0x1a200fcf1a200cff1a2001071a2000f01a2000cc1a20000f1320ffff1320f0fc1320c1f71320c0ff1320387f13201c7f132018ff1320107013200fcf13200cff13200107132000f0132000cc1320000f1122ffff1122f0fc1122c1f71122c0ff1122387f11221c7f112218ff1122107011220fcf11220cff11220107112200f0))) else (if j<8 then (if j<6 then 0x1b2700e71b2700cf1b2700001b22fcff1b22f0f01b22e7ff1b22e4d81b22e1c31b22e0f81b22e0dc1b22e0c71b22cfff1b22c4f81b22c1e31b22c0fc1b22c0e71b2211771b22107f1b220f0f1b220ccf1b2201f71b2200ff1b2200c01b22000c1a20ffff1a20f0fc1a20c1f71a20c0ff1a20387f1a201c7f1a2018ff1a201070 else (if j<7 then 0x1e28107f1e280f0f1e280ccf1e2801f71e2800ff1e2800c01e28000c1e00ffff1e00f0fc1e00c1f71e00c0ff1e00387f1e001c7f1e0018ff1e0010701e000fcf1e000cff1e0001071e0000f01e0000cc1e00000f1b27f1f71b27f0ff1b27ccff1b27c0f01b271f7f1b27107c1b270fff1b270c0f1b2701e31b2701c71b2700fc else 0x1f02e4d81f02e1c31f02e0f81f02e0dc1f02e0c71f02cfff1f02c4f81f02c1e31f02c0fc1f02c0e71f0211771f02107f1f020f0f1f020ccf1f0201f71f0200ff1f0200c01f02000c1e28fcff1e28f0f01e28e7ff1e28e4d81e28e1c31e28e0f81e28e0dc1e28e0c71e28cfff1e28c4f81e28c1e31e28c0fc1e28c0e71e281177)) else (if j<9 then 0x1f20e0dc1f20e0c71f20cfff1f20c4f81f20c1e31f20c0fc1f20c0e71f2011771f20107f1f200f0f1f200ccf1f2001f71f2000ff1f2000c01f20000c1f07f1f71f07f0ff1f07ccff1f07c0f01f071f7f1f07107c1f070fff1f070c0f1f0701e31f0701c71f0700fc1f0700e71f0700cf1f0700001f02fcff1f02f0f01f02e7ff else (if j<10 then 0x1f2fc1f71f2fc0ff1f2f387f1f2f1c7f1f2f18ff1f2f10701f2f0fcf1f2f0cff1f2f01071f2f00f01f2f00cc1f2f000f1f23f1f71f23f0ff1f23ccff1f23c0f01f231f7f1f23107c1f230fff1f230c0f1f2301e31f2301c71f2300fc1f2300e71f2300cf1f2300001f20fcff1f20f0f01f20e7ff1f20e4d81f20e1c31f20e0f8 else 0x330000cc3300000f3102ffff3102f0fc3102c1f73102c0ff3102387f31021c7f310218ff3102107031020fcf31020cff31020107310200f0310200cc3102000f3000f1f73000f0ff3000ccff3000c0f030001f7f3000107c30000fff30000c0f300001e3300001c7300000fc300000e7300000cf300000001f2fffff1f2ff0fc)))) else (if j<17 then (if j<14 then (if j<12 then 0x3b020f0f3b020ccf3b0201f73b0200ff3b0200c03b02000c3a00ffff3a00f0fc3a00c1f73a00c0ff3a00387f3a001c7f3a0018ff3a0010703a000fcf3a000cff3a0001073a0000f03a0000cc3a00000f3300ffff3300f0fc3300c1f73300c0ff3300387f33001c7f330018ff3300107033000fcf33000cff33000107330000f0 else (if j<13 then 0x3e0800ff3e0800c03e08000c3b07f1f73b07f0ff3b07ccff3b07c0f03b071f7f3b07107c3b070fff3b070c0f3b0701e33b0701c73b0700fc3b0700e73b0700cf3b0700003b02fcff3b02f0f03b02e7ff3b02e4d83b02e1c33b02e0f83b02e0dc3b02e0c73b02cfff3b02c4f83b02c1e33b02c0fc3b02c0e73b0211773b02107f else 0x3f00e0c73f00cfff3f00c4f83f00c1e33f00c0fc3f00c0e73f0011773f00107f3f000f0f3f000ccf3f0001f73f0000ff3f0000c03f00000c3e08fcff3e08f0f03e08e7ff3e08e4d83e08e1c33e08e0f83e08e0dc3e08e0c73e08cfff3e08c4f83e08c1e33e08c0fc3e08c0e73e0811773e08107f3e080f0f3e080ccf3e0801f7)) else (if j<15 then 0x3f0fc0ff3f0f387f3f0f1c7f3f0f18ff3f0f10703f0f0fcf3f0f0cff3f0f01073f0f00f03f0f00cc3f0f000f3f03f1f73f03f0ff3f03ccff3f03c0f03f031f7f3f03107c3f030fff3f030c0f3f0301e33f0301c73f0300fc3f0300e73f0300cf3f0300003f00fcff3f00f0f03f00e7ff3f00e4d83f00e1c33f00e0f83f00e0dc else (if j<16 then 0xc382e0dcc382e0c7c382cfffc382c4f8c382c1e3c382c0fcc382c0e7c3821177c382107fc3820f0fc3820ccfc38201f7c38200ffc38200c0c382000cc280ffffc280f0fcc280c1f7c280c0ffc280387fc2801c7fc28018ffc2801070c2800fcfc2800cffc2800107c28000f0c28000ccc280000f3f0fffff3f0ff0fc3f0fc1f7 else 0xc688c4f8c688c1e3c688c0fcc688c0e7c6881177c688107fc6880f0fc6880ccfc68801f7c68800ffc68800c0c688000cc387f1f7c387f0ffc387ccffc387c0f0c3871f7fc387107cc3870fffc3870c0fc38701e3c38701c7c38700fcc38700e7c38700cfc3870000c382fcffc382f0f0c382e7ffc382e4d8c382e1c3c382e0f8))) else (if j<20 then (if j<18 then 0xc78300cfc7830000c780fcffc780f0f0c780e7ffc780e4d8c780e1c3c780e0f8c780e0dcc780e0c7c780cfffc780c4f8c780c1e3c780c0fcc780c0e7c7801177c780107fc7800f0fc7800ccfc78001f7c78000ffc78000c0c780000cc688fcffc688f0f0c688e7ffc688e4d8c688e1c3c688e0f8c688e0dcc688e0c7c688cfff else (if j<19 then 0xc7cb0fcfc7cb0cffc7cb0107c7cb00f0c7cb00ccc7cb000fc78fffffc78ff0fcc78fc1f7c78fc0ffc78f387fc78f1c7fc78f18ffc78f1070c78f0fcfc78f0cffc78f0107c78f00f0c78f00ccc78f000fc783f1f7c783f0ffc783ccffc783c0f0c7831f7fc783107cc7830fffc7830c0fc78301e3c78301c7c78300fcc78300e7 else 0xcfc3387fcfc31c7fcfc318ffcfc31070cfc30fcfcfc30cffcfc30107cfc300f0cfc300cccfc3000fc7ceffffc7cef0fcc7cec1f7c7cec0ffc7ce387fc7ce1c7fc7ce18ffc7ce1070c7ce0fcfc7ce0cffc7ce0107c7ce00f0c7ce00ccc7ce000fc7cbffffc7cbf0fcc7cbc1f7c7cbc0ffc7cb387fc7cb1c7fc7cb18ffc7cb1070)) else (if j<21 then 0xe080ffffe080f0fce080c1f7e080c0ffe080387fe0801c7fe08018ffe0801070e0800fcfe0800cffe0800107e08000f0e08000cce080000fcfc6ffffcfc6f0fccfc6c1f7cfc6c0ffcfc6387fcfc61c7fcfc618ffcfc61070cfc60fcfcfc60cffcfc60107cfc600f0cfc600cccfc6000fcfc3ffffcfc3f0fccfc3c1f7cfc3c0ff else (if j<22 then 0xe200c0ffe200387fe2001c7fe20018ffe2001070e2000fcfe2000cffe2000107e20000f0e20000cce200000fe182fcffe182f0f0e182e7ffe182e4d8e182e1c3e182e0f8e182e0dce182e0c7e182cfffe182c4f8e182c1e3e182c0fce182c0e7e1821177e182107fe1820f0fe1820ccfe18201f7e18200ffe18200c0e182000c else 0xe3070fffe3070c0fe30701e3e30701c7e30700fce30700e7e30700cfe3070000e302fcffe302f0f0e302e7ffe302e4d8e302e1c3e302e0f8e302e0dce302e0c7e302cfffe302c4f8e302c1e3e302c0fce302c0e7e3021177e302107fe3020f0fe3020ccfe30201f7e30200ffe30200c0e302000ce200ffffe200f0fce200c1f7))))) else (if j<34 then (if j<28 then (if j<25 then (if j<24 then 0xe6080ccfe60801f7e60800ffe60800c0e608000ce380fcffe380f0f0e380e7ffe380e4d8e380e1c3e380e0f8e380e0dce380e0c7e380cfffe380c4f8e380c1e3e380c0fce380c0e7e3801177e380107fe3800f0fe3800ccfe38001f7e38000ffe38000c0e380000ce307f1f7e307f0ffe307ccffe307c0f0e3071f7fe307107c else 0xe700e0f8e700e0dce700e0c7e700cfffe700c4f8e700c1e3e700c0fce700c0e7e7001177e700107fe7000f0fe7000ccfe70001f7e70000ffe70000c0e700000ce608fcffe608f0f0e608e7ffe608e4d8e608e1c3e608e0f8e608e0dce608e0c7e608cfffe608c4f8e608c1e3e608c0fce608c0e7e6081177e608107fe6080f0f) else (if j<26 then 0xe70ff0fce70fc1f7e70fc0ffe70f387fe70f1c7fe70f18ffe70f1070e70f0fcfe70f0cffe70f0107e70f00f0e70f00cce70f000fe703f1f7e703f0ffe703ccffe703c0f0e7031f7fe703107ce7030fffe7030c0fe70301e3e70301c7e70300fce70300e7e70300cfe7030000e700fcffe700f0f0e700e7ffe700e4d8e700e1c3 else (if j<27 then 0xef8300f0ef8300ccef83000fef80f1f7ef80f0ffef80ccffef80c0f0ef801f7fef80107cef800fffef800c0fef8001e3ef8001c7ef8000fcef8000e7ef8000cfef800000ee88f1f7ee88f0ffee88ccffee88c0f0ee881f7fee88107cee880fffee880c0fee8801e3ee8801c7ee8800fcee8800e7ee8800cfee880000e70fffff else 0xef8ffcffef8ff0f0ef8fe7ffef8fe4d8ef8fe1c3ef8fe0f8ef8fe0dcef8fe0c7ef8fcfffef8fc4f8ef8fc1e3ef8fc0fcef8fc0e7ef8f1177ef8f107fef8f0f0fef8f0ccfef8f01f7ef8f00ffef8f00c0ef8f000cef83ffffef83f0fcef83c1f7ef83c0ffef83387fef831c7fef8318ffef831070ef830fcfef830cffef830107))) else (if j<31 then (if j<29 then 0xf030e4d8f030e1c3f030e0f8f030e0dcf030e0c7f030cffff030c4f8f030c1e3f030c0fcf030c0e7f0301177f030107ff0300f0ff0300ccff03001f7f03000fff03000c0f030000cf000fffff000f0fcf000c1f7f000c0fff000387ff0001c7ff00018fff0001070f0000fcff0000cfff0000107f00000f0f00000ccf000000f else (if j<30 then 0xf102e0dcf102e0c7f102cffff102c4f8f102c1e3f102c0fcf102c0e7f1021177f102107ff1020f0ff1020ccff10201f7f10200fff10200c0f102000cf0f0f1f7f0f0f0fff0f0ccfff0f0c0f0f0f01f7ff0f0107cf0f00ffff0f00c0ff0f001e3f0f001c7f0f000fcf0f000e7f0f000cff0f00000f030fcfff030f0f0f030e7ff else 0xf132ccfff132c0f0f1321f7ff132107cf1320ffff1320c0ff13201e3f13201c7f13200fcf13200e7f13200cff1320000f107f1f7f107f0fff107ccfff107c0f0f1071f7ff107107cf1070ffff1070c0ff10701e3f10701c7f10700fcf10700e7f10700cff1070000f102fcfff102f0f0f102e7fff102e4d8f102e1c3f102e0f8)) else (if j<32 then 0xf1f200ccf1f2000ff1e6fffff1e6f0fcf1e6c1f7f1e6c0fff1e6387ff1e61c7ff1e618fff1e61070f1e60fcff1e60cfff1e60107f1e600f0f1e600ccf1e6000ff1e3fffff1e3f0fcf1e3c1f7f1e3c0fff1e3387ff1e31c7ff1e318fff1e31070f1e30fcff1e30cfff1e30107f1e300f0f1e300ccf1e3000ff132f1f7f132f0ff else (if j<33 then 0xf300f0f0f300e7fff300e4d8f300e1c3f300e0f8f300e0dcf300e0c7f300cffff300c4f8f300c1e3f300c0fcf300c0e7f3001177f300107ff3000f0ff3000ccff30001f7f30000fff30000c0f300000cf1f2fffff1f2f0fcf1f2c1f7f1f2c0fff1f2387ff1f21c7ff1f218fff1f21070f1f20fcff1f20cfff1f20107f1f200f0 else 0xf9c300f0f9c300ccf9c3000ff3f0fffff3f0f0fcf3f0c1f7f3f0c0fff3f0387ff3f01c7ff3f018fff3f01070f3f00fcff3f00cfff3f00107f3f000f0f3f000ccf3f0000ff330f1f7f330f0fff330ccfff330c0f0f3301f7ff330107cf3300ffff3300c0ff33001e3f33001c7f33000fcf33000e7f33000cff3300000f300fcff)))) else (if j<40 then (if j<37 then (if j<35 then 0xfbf2107ffbf20f0ffbf20ccffbf201f7fbf200fffbf200c0fbf2000cf9c6fffff9c6f0fcf9c6c1f7f9c6c0fff9c6387ff9c61c7ff9c618fff9c61070f9c60fcff9c60cfff9c60107f9c600f0f9c600ccf9c6000ff9c3fffff9c3f0fcf9c3c1f7f9c3c0fff9c3387ff9c31c7ff9c318fff9c31070f9c30fcff9c30cfff9c30107 else (if j<36 then 0xfe1c0107fe1c00f0fe1c00ccfe1c000ffe08f1f7fe08f0fffe08ccfffe08c0f0fe081f7ffe08107cfe080ffffe080c0ffe0801e3fe0801c7fe0800fcfe0800e7fe0800cffe080000fbf2fcfffbf2f0f0fbf2e7fffbf2e4d8fbf2e1c3fbf2e0f8fbf2e0dcfbf2e0c7fbf2cffffbf2c4f8fbf2c1e3fbf2c0fcfbf2c0e7fbf21177 else 0xfee018fffee01070fee00fcffee00cfffee00107fee000f0fee000ccfee0000ffe38fffffe38f0fcfe38c1f7fe38c0fffe38387ffe381c7ffe3818fffe381070fe380fcffe380cfffe380107fe3800f0fe3800ccfe38000ffe1cfffffe1cf0fcfe1cc1f7fe1cc0fffe1c387ffe1c1c7ffe1c18fffe1c1070fe1c0fcffe1c0cff)) else (if j<38 then 0xff0001c7ff0000fcff0000e7ff0000cfff000000fef8fcfffef8f0f0fef8e7fffef8e4d8fef8e1c3fef8e0f8fef8e0dcfef8e0c7fef8cffffef8c4f8fef8c1e3fef8c0fcfef8c0e7fef81177fef8107ffef80f0ffef80ccffef801f7fef800fffef800c0fef8000cfee0fffffee0f0fcfee0c1f7fee0c0fffee0387ffee01c7f else (if j<39 then 0xff061c7fff0618ffff061070ff060fcfff060cffff060107ff0600f0ff0600ccff06000fff03ffffff03f0fcff03c1f7ff03c0ffff03387fff031c7fff0318ffff031070ff030fcfff030cffff030107ff0300f0ff0300ccff03000fff00f1f7ff00f0ffff00ccffff00c0f0ff001f7fff00107cff000fffff000c0fff0001e3 else 0xff1e0f0fff1e0ccfff1e01f7ff1e00ffff1e00c0ff1e000cff0ffcffff0ff0f0ff0fe7ffff0fe4d8ff0fe1c3ff0fe0f8ff0fe0dcff0fe0c7ff0fcfffff0fc4f8ff0fc1e3ff0fc0fcff0fc0e7ff0f1177ff0f107fff0f0f0fff0f0ccfff0f01f7ff0f00ffff0f00c0ff0f000cff06ffffff06f0fcff06c1f7ff06c0ffff06387f))) else (if j<43 then (if j<41 then 0xff3300ffff3300c0ff33000cff30ffffff30f0fcff30c1f7ff30c0ffff30387fff301c7fff3018ffff301070ff300fcfff300cffff300107ff3000f0ff3000ccff30000fff1efcffff1ef0f0ff1ee7ffff1ee4d8ff1ee1c3ff1ee0f8ff1ee0dcff1ee0c7ff1ecfffff1ec4f8ff1ec1e3ff1ec0fcff1ec0e7ff1e1177ff1e107f else (if j<42 then 0xff3ae0c7ff3acfffff3ac4f8ff3ac1e3ff3ac0fcff3ac0e7ff3a1177ff3a107fff3a0f0fff3a0ccfff3a01f7ff3a00ffff3a00c0ff3a000cff33fcffff33f0f0ff33e7ffff33e4d8ff33e1c3ff33e0f8ff33e0dcff33e0c7ff33cfffff33c4f8ff33c1e3ff33c0fcff33c0e7ff331177ff33107fff330f0fff330ccfff3301f7 else 0xffc0c0ffffc0387fffc01c7fffc018ffffc01070ffc00fcfffc00cffffc00107ffc000f0ffc000ccffc0000fff3ff1f7ff3ff0ffff3fccffff3fc0f0ff3f1f7fff3f107cff3f0fffff3f0c0fff3f01e3ff3f01c7ff3f00fcff3f00e7ff3f00cfff3f0000ff3afcffff3af0f0ff3ae7ffff3ae4d8ff3ae1c3ff3ae0f8ff3ae0dc)) else (if j<44 then 0xffe70fffffe70c0fffe701e3ffe701c7ffe700fcffe700e7ffe700cfffe70000ffe2fcffffe2f0f0ffe2e7ffffe2e4d8ffe2e1c3ffe2e0f8ffe2e0dcffe2e0c7ffe2cfffffe2c4f8ffe2c1e3ffe2c0fcffe2c0e7ffe21177ffe2107fffe20f0fffe20ccfffe201f7ffe200ffffe200c0ffe2000cffc0ffffffc0f0fcffc0c1f7 else (if j<45 then 0xfff301c7fff300fcfff300e7fff300cffff30000fff0fcfffff0f0f0fff0e7fffff0e4d8fff0e1c3fff0e0f8fff0e0dcfff0e0c7fff0cffffff0c4f8fff0c1e3fff0c0fcfff0c0e7fff01177fff0107ffff00f0ffff00ccffff001f7fff000fffff000c0fff0000cffe7f1f7ffe7f0ffffe7ccffffe7c0f0ffe71f7fffe7107c else 0xfffffffffffff0fcffffc1f7ffffc0ffffff387fffff1c7fffff18ffffff1070ffff0fcfffff0cffffff0107ffff00f0ffff00ccffff000ffff3f1f7fff3f0fffff3ccfffff3c0f0fff31f7ffff3107cfff30ffffff30c0ffff301e3)))))); (q >>> (32*(i%32))) &&& 0xffffffff
def board (i : ℕ) := if i<219 then smallCode i else coreMask + rootKey (i-219)
def value (i : ℕ) := let j:=i/64; let q:ℕ:=(if j<13 then (if j<6 then (if j<3 then (if j<1 then 0x1040700c010080100001000000000200061200600882000000008000002008c00000200800010822 else (if j<2 then 0xc000002000000000000140438c0010000000001800100000180000000008c001808b0000201400 else 0x40000000000000065000010000000020000000800000000000003800000000000030100000000)) else (if j<4 then 0x4000000000100010060000500002000080080010082 else (if j<5 then 0x100000000000000000004000000000000000000000000000000000000000000000000800008040 else 0xa000000))) else (if j<9 then (if j<7 then 0x50000000008000000000000000000000000000000 else (if j<8 then 0x8000080400000000000000000000000000000000000000000 else 0x400004020000000000000000000000000000a00000000100)) else (if j<11 then (if j<10 then 0x8000000000000000c00000000140000000000000000000000000000000000000000000000000000 else 0xc0000000014000000000000000000000000000000000000000000) else (if j<12 then 0x0 else 0x0)))) else (if j<20 then (if j<16 then (if j<14 then 0x200840100006000000000000000000000000000000180050000000000000000000000000 else (if j<15 then 0x190002000030000000000000000000000000000000000000000000000000000000000000000 else 0xc000000000000000000000000000000000000000000000000080000000)) else (if j<18 then (if j<17 then 0x40000000000000000000000000000000000000000000000000000000000032000400006 else 0x10000b04000180000000018c00000000000000000000000040000002) else (if j<19 then 0x0 else 0x8000000000000000000000000000000000000000000000000000000000000000))) else (if j<23 then (if j<21 then 0x20000000000028003 else (if j<22 then 0xc0018000000001940800000000000000008021004a00200000000014000200518c000000000000 else 0x10042009400400000000000d2001c00018000000000000000000000000003)) else (if j<25 then (if j<24 then 0x3014000000000000080000000000000000000000000000000000802000400080200000000000 else 0xc0020000000003800060184280000000000000000000000000000000000000000000) else (if j<26 then 0x1000000000000000000000000000c00000000000000000000000000000000000000000000000 else 0x8020007000000000a00000))))); (q >>> (5*(i%64))) &&& 0x1f
def start (i : ℕ) := let j:=i/64; let q:ℕ:=(if j<13 then (if j<6 then (if j<3 then (if j<1 then 0xdc43520d203140bcc2eb0b8c2da0b2c2bd0ad82af0a8c29b0a4828a09cc26b097825508d822e08201e907801da073c1c306e41a905f817405b0165057014504dc124045c10a04080f103a00df03480c602ec0b402b408401f406c019805f015804f012404100d00290070011002c000 else (if j<2 then 0x21fc87521a8860215884920e48302084816202c8011fe07ef1fa47e21f647c11e8878e1d2c6f11b346a61a046741990659194464618f8629187860e18145f816d05a81688594163458615e05681498520146451114104f913b84cb128849a120c4350fb83cf0f003b40eb43980e1837c else 0x2f44bc42ec8ba82e28b5c2d34b212c24ae62b70ad52b30ac52adca9b2a4ca8c2a0ca7b29d4a6d2994a5f2964a53292ca4028e4a3228b0a152820a0027e89e927849d927389c126e89b32610979259c95f253094324f093324a8922245490623ec8d223248b822c88a922748952234886)) else (if j<4 then 0x3a58e933a48e913a40e8f3a38e8d3a30e8b3a28e893a20e873a18e8539f0e7739d0e6f39b0e673990e623970e573950e51393ce473904e3d38dce31388ce203864dc73604d7335a8d5e353cd0c3410cf73394cd23330cc032d4c9d3238c8431b8c35306cc133024c022fdcbf02f88bdb else (if j<5 then 0x420907b41dd067418d0604171059414d0504139047410d04040f503b40b501b402d0043ff4fdf3f6cfcf3f0cfbe3ec8faf3eacfa33e80f943e3cf8a3dbcf6a3d98f573d30f453ce8f373cbcf283c94f193c48f0b3bc4eea3b90ed83b44ecb3b18ec13ae8eb43ac4ead3a98ea13a78e9c else 0x43ed0fa43e50f843dd0f643d50f443cd0f243c50f043bd0ee43b50ec43ad0ea43a50e8439d0e643950e4438d0e243850e0437d0de43750dc436d0da43650d8435d0d643550d4434d0d243450d0433d0ce43350cc432d0ca43250c8431d0bf42e10b242b10a4427909a425508d4221084))) else (if j<9 then (if j<7 then 0x464118d4629188461518045f117845d917445c516e45b516c45ad16a45a5168459d1664595164458d16245851604561155453d149450513b44dd13244a9125448511f4461114444d1124445110443d10e443510c442d10a4425108441d1064415104440d102440510043fd0fe43f50fc else (if j<8 then 0x4959253493d24c4925246491124148f523a48dd23548c922d48a5225488d221487921b485120e482520247e51f147b11e647751d647451cf47251c4470d1c247051c046fd1be46f51bc46ed1ba46e51b846dd1b646d51b446cd1b246c51b046bd1ad46a51a6468919f4671199465d194 else 0x4e753934e253824ded3724dad36a4da53684d9d3664d953644d8d3624d853604d7d35e4d753544d313454cf93354c9d31a4c413074c052ec4ba92df4b492d04b392cb4b212c64b092bf4af12b74ac92b04ab92aa4aa12a04a752974a452894a0d27f49e927249b5269499d260497125a)) else (if j<11 then (if j<10 then 0x520d47551a14625171447511143650c542e50994225061413504140c501d4004ff53fb4fdd3f44fcd3f24fc53f04fbd3ee4fb53ec4fad3ea4fa53e84f9d3e64f953e44f8d3e24f853e04f7d3de4f753dc4f6d3da4f653d84f5d3d64f553d44f4d3d24f453ca4f0d3bb4ee13b14ea13a5 else 0x5895624585160f57fd5fc57e15ec57a55dc575d5d256f15b756cd5a0566d598564158c560957d55e957655c556a559d565558555e55555505535548551554054f553b54d553054b552a54a151554254f853c94ec53794db53354bc52e14b552c54ae52a54a6529149e52694975251492) else (if j<12 then 0x5a116835a096815a0167f59f967d59f167b59e967959e167759d967559d167059b966a599d662597965c596565559496505931649591d6465915644590d642590564058fd63e58f563c58ed63a58e563858dd63658d563458cd63258c563058bd62e58b562c58ad62a58a5628589d626 else 0x5d297495d217475d197455d117435d097415d0173f5cf973d5cf173b5ce97395ce17375cd97355cd17335cc972e5cb17285c957205c7171a5c5d7135c4170e5c297075c156fb5bd56f25bb16e95b8d6df5b756d55b3d6cc5b216c55af56b65aa16a45a796985a556895a216875a19685)))) else (if j<20 then (if j<16 then (if j<14 then 0x6415904640d90264058fa63a98d163398ca63158c262a58a1625d81c604d80d600d80260058005ffd7fe5ff57fc5fed7fa5fe57f85fdd7f65fd57e45f757c65f057bb5ebd7aa5e717965e4177c5dd97715d7175b5d697595d617575d597555d517535d497515d4174f5d3974d5d3174b else (if j<15 then 0x65ed97465b5965657995b655194f6529947650193c64e593864dd93664d593464cd93264c593064bd92e64b592c64ad92a64a5928649d9266495924648d9226485920647d91e647591c646d91a6465918645d9166455914644d9126445910643d90e643590c642d90a6425908641d906 else 0x6aedab76ad1ab06ab5aa76a91aa26a65a956a49a8f6a31a6d6965a516931a20684da0f6825a08681da066815a04680da026805a0067fd9fe67f59fc67ed9fa67e59f867dd9f667d59f467b59e867959e067759d767519d267259c467059be66ed9b366b19a26675993664198c660d97e)) else (if j<18 then (if j<17 then 0x73c9ce9736dccb7269c8b7211c6e7199c5b7155c4d7105c34708dc14701dbff6fadbe76f6dbcd6f11bba6ecdbac6e91b986e21b7b6dc9b6b6d65b536d21b3c6cedb3a6ce5b386cddb366cd5b346ccdb326cc5b306cbdb2e6ca5b266c7db186c41b096c19aff6be9af56bc9aeb6b9dae4 else 0x7e75f8e7dcdf6f7db1f687d95f5f7d71f5a7d3df4b7d21f457d09f397cb9f237c6df0a7be9ef67bb5ee67b51eb97ad9eb27ab5eaa7a45e8379d9e0c77fddf377a5db876d1db176b5daa7685d9e7671d93763dd8c7625d8675edd6d7579d56752dd3774c1d217465d107415d0173f1cf6) else (if j<19 then 0x813a04d813204b812a0498122047811a0458112043810a041810203f80fa03d80f203b80ea03980e203780da03580d203380ca03180c202f80ba02d80b202b80aa02980a2027809a0258092023808a021808201f807a01d807201b804e00a8011ffa7fc5fe47f5dfc87f01fbb7ea9fa6 else 0x85721588522144846e1178452110843610784020fe83b60e9839a0df83720bc82aa09f826a08f820a07e81da07581d207381ca07181c206f81ba06d81b206b81aa06981a2067819a0658192063818a061818205f817a05d817205b816a0598162057815a0558152053814a051814204f))) else (if j<23 then (if j<21 then 0x8b7e2de8b762dc8b6e2da8b662d88b5e2d68b562d48b4e2d28b462d08b3e2ce8b362cc8b2e2ca8b262c88b1e2c68b162c48b0e2c28b062c08afe2be8af62bc8aee2ba8ae62b88ab62a48a3e28b8a1a27689ca262896a24f88a221e885e1ff87be1e0874e1c786fe1b8866618e861a181 else (if j<22 then 0x954e548951653d94da53394ae525947e510942a50593ee4f1939a4d8934a4cb930e4bd92ce4a59262474919e45b913a44590f643890ce42d909a421906e41490224048fee3f28fba3df8f3a3c08ebe3a58e463798db23598d4a32d8c9a3148ba62e88b9e2e68b962e48b8e2e28b862e0 else 0x9e4e7929e467909e3e78e9e3678c9e2e78a9e267889e1e7869dfa7779dce76f9daa7649d8275b9d5674a9d1e73f9cde7349c7e7129bee6e69b826b59aae69e9a2a687996665498f260297ce5ef97b25e897965e0976a5d897425cc97265c397025b3969a596963257f95da573959655a)) else (if j<25 then (if j<24 then 0xa612979a5ba966a55e947a502936a4b2920a44690ba4128fca3da8eda3828d1a2c28a3a25a888a21e886a216884a20e882a206880a1fe87ea1f687ca1ee87aa1e6878a1de876a1d6874a1ce836a0ca82fa0ae828a08e820a07a80da026806a00e8009f9a7cd9f0a7bb9ebe7a09e76794 else 0xb04ac11b01ec01afdebf1afaabe4af7abd7af4abcdaec6bacaea2b9fae26b7cada2b54ad3ab16ac32af6ab7eadca9f6a79a9729fea7f69fca7ee9faa7e69f8a7de9f6a7d69f4a7ce9f2a7c69f0a7be9eea7b69eca7ae9eaa7a69c4a7029bda6e69b6a6b69aaa6a299ca662995a64a98f) else (if j<26 then 0xb69ed98b61ed79b5c6d6ab562d53b526d32b48ad1eb46ed17b452d0fb432d0ab402cfcb3e6cf6b3cece7b366cc8b2fecb1b28ac9fb23ac85b1f2c75b1bac66b17ec55b13ac47b10ac3bb0dac2db09ac25b092c23b08ac21b082c1fb07ac1db072c1bb06ac19b062c17b05ac15b052c13 else 0xbad2ea2ba32e89ba16e80b9f6e69b986e57b7a2ddfb766dcfb71adbcb6d6dae))))); (q >>> (14*(i%64))) &&& 0x3fff
def steps (i : ℕ) := let j:=i/64; let q:ℕ:=(if j<13 then (if j<6 then (if j<3 then (if j<1 then 0x16784b23e184081e3438718184882e206893e2129e121850c103d5090e1c4171c4c68d10444891a2c5870e9c3100c1c4070c2068b182c30b else (if j<2 then 0xc2050a12347891c2c58a12243071254f9381591a6483080a102c414143c48d843030e0c1c70d84183881a285235220a4a887478b0e4c90a else 0x123490a3cb47ac308c507121c69b0e1c4870c203860c1838b0e1c31618203110e2058b0c1950b1c208880e244881a385a7123c309181c386)) else (if j<4 then 0xc08081020408102040810204081121418506141820c14183041c2830c187030f4a10d122c74010308110c285171c24a36341c507161c587 else (if j<5 then 0x41c190060c1830c0c107060c1821c488070e7820c1814602061c10c0a14d85083858716084060430387341c30a0e182850c141030c10102 else 0x20408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102203860c1c283081c203))) else (if j<9 then (if j<7 then 0x80c1820614204040818302040810204081020408102044020c1838506103840608383020408102040810204081020408102040810204081 else (if j<8 then 0x80c203060c103080c182061420404081830e18287101c20510182020c1008102040810204081020408102040810204082080c203060c103 else 0x10285070e2438102040810204081020408102244070e2070c1420294042c602040c182080c1850a0810404201060c1c283081c203041c182)) else (if j<11 then (if j<10 then 0x1c346060c5018e080840312101030818102060808102040810204081020408102040810204081020408102040810204081021c388041c482 else 0x204805200818b04342852c14212080840312101030818102060848506141850608305060c11318443061c0c711060c1830a0c106060c182) else (if j<12 then 0x204081020408102040810204081021010406142020610182080c10102040810204081020408102040810204081020408102040810204081 else 0x20408102040810204081020408102040810204081021010406142020610182080c10a0c0c3030c101080c0c203101c7040c1418c0204081)))) else (if j<20 then (if j<16 then (if j<14 then 0x2040810218818040c20232205771218401020408102040810204081024039608145041a183130c149810204081020408102040810204081 else (if j<15 then 0x41c3870c0838408083030404081020408102040810204081020408102040810204081020408102040810204081020408102040810204081 else 0x520c1830614102120c182067ca0808b05830c04081020408102040810204081020408102043040610185040848406081870c2420a040c404)) else (if j<18 then (if j<17 then 0x61c7105c3c394102c308183488f1a20a04183848a0e1c38c2034407241858c02040810204081020408102042020e1c386041c2040418182 else 0x123cd83060c18504085830608189162c3911c0c48624641030808c0e1b8c68c10c4183060c4820424183040c58e1e205940e3c389140c205) else (if j<19 then 0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081102430a123468f1014884 else 0x4810803520c1830614302220c186068090b082c5831004081020408102040810204081020408102040810204081020408102040810204081))) else (if j<23 then (if j<21 then 0x2040810204081020408102040810204081020408102040810204081020408102040811624a83083c190102d38a0e5c80f1a303863a2c384 else (if j<22 then 0xe281080c083860c30305122450c0a1838514386a11a305880e102050c10286180c409063c88e22209151a402a30c4540102040810204081 else 0x204081020408102040810204386060c205061028b041c4022a34b950aa440d24096042ee0783060c1840c08403061818d1a4050d100870a)) else (if j<25 then (if j<24 then 0x162c5871e3830a12307050c1c289183d08d1a34081020408102040810204081020408102040bd060c1830808111060c10334645861834109 else 0x20448612183850c1828532142082c34a140ad44162a0af03376c081020408102040810204081020408102040a5060c183100810c060c103) else (if j<26 then 0xc3c88d0e1c905145c783060c1840408503060818b1a3c40e1c08809121c3880e283870a1c2890e040810204081020408102040810204081 else 0x3122a08184044840ace243081228387))))); (q >>> (7*(i%64))) &&& 0x7f
def tok (i : ℕ) := let j:=i/64; let q:ℕ:=(if j<93 then (if j<46 then (if j<23 then (if j<11 then (if j<5 then (if j<2 then (if j<1 then 0x260725061b201f1514221a281e1a07281e1a180528013001602800181914120528021e302422000b1619000909182600001819140700180f1d0018191c19071f else 0x60202f1e2b06602902312f131b210b191a0600022b262424050b2129211a062c020560000d09171806021b1910051d000500102823230318262425221a280918) else (if j<3 then 0x203051535020306020d030502000d0d0602000560310a1e2d360560313235322f323801001c1030131400302c3500303134311b37210b191a0600022d022c0a else (if j<4 then 0x72200300b1500301114110717212f0e11162d2b2c29212f003330300d0226253402132b29252e101106020305352e020306020016151060213002000d181106 else 0x1e2c2d232b2a2a2230130b031c32272d0006072c072227182629212f272d0006072c0722332627212f272d0006072c0722382627212f00003100030630332d2b))) else (if j<8 then (if j<6 then 0x22303e1c603c3d3b383237401d60363234352538000b06000d161c1b60000f142d2e29272029282e1c2a29271e2c2d1901082328271d151c2a2230292e2a291f else (if j<7 then 0x6035382160374036172d2b2230302b291a25341c60253817000f1019090f26251b1a2811202e252a26251b1a28291f2726261e2c2d1b0108231327251e60252a else 0x3150e1a001f000e0f200507003216213021340207040234340330300207040226251b1a28090060070018070006120709000f100b25242222270306073e3c1d)) else (if j<9 then 0x232b2a2a223031271c34000207060008073620600e151c1b3e3d3837402709103b030e0e1a2224000e0f200507003a3934333c37020704021f60361a25342538 else (if j<10 then 0x372230312f120c273d2b2c263400030b191a0602062c32000b0c310c273d2b2c263400083d0008372b2a390207080736361436162c2d2432292e02070807362d else 0xb01030037342f2d143d02000f10170306350703350718183531322d2b1c60362a600b3603021b1910051d07020002000f10332216002c322e2c10230a110008)))) else (if j<17 then (if j<14 then (if j<12 then 0x100363538392a60293c0b01032160072b600b01033e08032b293d29401e0714346031322d2b020207061b1910051d1407070203063407070060071300363538 else (if j<13 then 0x72806404102070807362e0207080736342e1b00361631322d2b0018191412140706393c2b603b440b01032260071328063a001407361b1b2d2d3729071b15 else 0x1610151f00380c1400381013100716056030161e0e1d0e200d2e1e2d1e3028230a0a2b1a000d1b23091718060202066003010917180602022360074216001819)) else (if j<15 then 0x26251b1a280108213f602f3b010801082022401e00380c161b253f603027353f60303134312931372f353130140b1316262433342a32313129371d071c100b13 else (if j<16 then 0x601a18212f402e2b01083a0108402b3129371c6001083b130006010817090108083935330f1015272a406029373b2e2d3c010801084001083a010817402e2d3c else 0x2e2b1e6001083b2b3129371e2529010c1b01083a0b402f301643600108193a19402f3027352b31436030262e2d252e2b2d3334270f000607152b31322a404040))) else (if j<20 then (if j<18 then 0xf24010c1b000c081818191b00380c1b3b2f30164460191911393f603b2f3027352b31446030262e3b2d252e3b2b2d3334270f000607152b31322a21213b2f3b else (if j<19 then 0xe15262f343528302f252432120010161d1c32332b302f251223322a3817353233322a38124560454101084043441d6001083c3f4121600108413e471e2500 else 0x222d3c4b602d404a6014121c3536312f3d401f0d171228362d321231272f2e262f2d2e343528192d32332b192f2d1212192d322a3828313036000e152432312f)) else (if j<21 then 0x3c3c19322239162c32332b22223c303c2f2c1212193c2c322a380a410a3b2e3d121833193a0a3c141c3536312f2f3a36350010161c2b2a3824242f3a3e1c3112 else (if j<22 then 0x34352b3332322a38526046420a4144454d60424c60423f481f07171222393c1a1a3a393c303128362c321222393c31272f3c2e262f3c2c2e3435283032320910 else 0x81d00172416202d322a38220b181c1214070a3536312f17121204143a390b010704390b1c1c393536312f0d114b60040b3a1e051b04000604313632312726))))) else (if j<34 then (if j<28 then (if j<25 then (if j<24 then 0x16262500060401031f001759603a183a1a303128362d32596031272f2e262f2d2e343528361e2c2b293620292e100d190b3a162d32332b3a22302f2d241e080b else 0x75a22600100081e1c1321291c0d03242008020207075a216001000502050207075a1c600100081e1c13211e08020207075a2819191f141f203a35000f070518) else (if j<26 then 0x40d21210806010a0b60075a0004281616210806010a0305050b075a0004212906010a0a60075a590d3738271c1c3b000417010a0200030e075a010f010a0302 else (if j<27 then 0x2f15230336353801021f003229290c320307022c2d075a31303f01000107075a0108010a0960075a4301000107075a2819191f00590e1f203a351a3d31303f00 else 0x25021e112f2e150c0103070d60075a3102390113243213310c2719172c3d2b28000837282e263401002f00373703070c60075a5e603e13000610093231340107))) else (if j<31 then (if j<29 then 0x12123231342829202e242a2660291f273426261e2c2d290c08231313241e6034242a22300113243213310c271e172c382b280738282e26340109030f0f1a2f25 else (if j<30 then 0x3a37400100083d0008372b2a39423e083d4041073e073e3b44012e003333373c2d373b182629380238353e2e150c3703070e60075a171c1200320926270f2660 else 0x3902062f350f050e163427402e2f31320f2a402e2f29372436020708005a236001002f2d1826290228312008020207075a043535393e3c393d1d6035383a2160)) else (if j<32 then 0x40c303f02040c4202140c02040c32304b593602005a305908005a32303f2f41032b3d020704024b603c51602f2e3d0038002f150260361235382b2a39070227 else (if j<33 then 0x3602070402484b4245020c444730474850600303221d1b1b280002070402431903150207050225253047020c3e020c27261b4448492f3a032b36020704024102 else 0x16605a076000000c5c0615605a28180300000c5c060d40003704400633324145020c4041446f6043473319032f15020705023230474b494f60030710101b00)))) else (if j<40 then (if j<37 then (if j<35 then 0x406355a080d015b04010b015b0d04010b015b3c2b1f0d261d04010b015b15393a35331a605a313c0b0b0019605a313e0b0b0018605a430b0b0017605a3e0b0b else (if j<36 then 0x306262631260300041b60310b34025a1b600206015b1e005a0818191d59020030005a001016015b1b20393a353302021f0007020d030609600200594b600901 else 0xd333140071c270007070b0103071c290007070b0103072e0007070b01031a21282704010b015b33151c0d3900593c020127605a34010707015b02090307020d)) else (if j<38 then 0x7070b0103494c3e6000594e60020128605a1f60010707015b43460d45483148493d6000594c600201040406355a32013807015b5e60040000065c5b3104085b else (if j<39 then 0x600c0e343241460d458c60444836340a1f2d3006602f381703042e2c2814301a091718060202005946444d604c603f48020129605a2060010707015b4a072900 else 0x500353342485b5a0f5d5d5a5a5e1d223b3c3735474a5b5a106001005e5d5b5a030d01005e5d5b5a0f5d5b5a0f5d1e353332601c6002070600070207023231))) else (if j<43 then (if j<41 then 0x223b3c37354246445b5a075d43465b5a075d3345466058341b1910051d071300060427322635000459075a5b5a300f60232e223100005e5d5b5a313500005e5d else (if j<42 then 0x454801005b5b5a0f5d48451922222d02004a5b5b5a126000005e5d4101004b4c5b2f3a0100445b2f410100465b5b5a116000005e5d4c5b5a075d2a2a35424b4e else 0x70500060409363443000b260c121102601d010707000f070d0c000f070518070006070a095b5a136000005e5d2f40444101005b3319020035334a4e5b464f60)) else (if j<44 then 0x182d363b3c2f1a181d1d172324393a3237362c1924252a39313f230300000011023634431f020000001102231f080200000011020e070a02001102026007000f else (if j<45 then 0xe151c2d363b3c2f1a0f050e171d172423393a3237362c0f1924252a39313f3d3b1a1d212f32202521201a19230f241e2221211d27313f2f38373d182b393836 else 0x37202f3d343935342a2937382e36352d3634353b3c2f2034393a32203634b9603439313f25241919051e1d27161919051a25202f38373d130e151c2b39383613)))))) else (if j<69 then (if j<57 then (if j<51 then (if j<48 then (if j<47 then 0xf23241800101113141b1e181d270b05141c051b1816181e2f38373d2b3938362d3b3c2f1a1d2423393a3237362c130f24252b39313f26201910051e35342a29 else 0xc150010111411071707071b1816181e096002025f4b601006105db86057000d0800100c4135342a293729bc60374335342a293735342a2937282a4825000a12) else (if j<49 then 0x323736c6602c1f2a39313f29383d39382e2d3b3c323a3939313f21071c20071e233c3d38362523071ec3601d271c071b110b141711161e2b311d213f3a380010 else (if j<50 then 0x15086021030a0609595a00003760000001592f38373d201f2b39373835202d353b3c2f112b00100c1a391f17c360391f1d1d191900100c231117c3602324393a else 0x83600d5a590204595a5e56295d111f580009061109595a00003460000001593c3d38362906111f2323c5601b181f3c3d38368b605a590204595a5e5658000f16))) else (if j<54 then (if j<52 then 0x204595a5e563634435808600609595a00003160000001593634433d3b00100c171ac3601d2f32c660313f363443035a525e524a8060581860595a59005d5e59 else (if j<53 then 0x1c2d363b3c2f37362c2b3917302f252432010810302f252432101306181d1dc06017212324393a3237362c0f1924252a39313f34035a525e5236344385605a59 else 0x6860022f022c2d213000025f5e360e02595a525e523486605a59040635595a5e563458090b3a595a0000326000000159342f38373dc060071c2b393836c06007)) else (if j<55 then 0x209302f32130a0a302f322e2900320920210c0502025f51600806085d2d1e1e240f1924253f3a1f160e3a200305413d3b17181d2f32bd60313f43573635445c else (if j<56 then 0x36352d3634353b3c2f4129373634412b3439172003141520392b411d34393a3241293736342b250106070106161c0724071e2b1d273439313fc160430f602e1c else 0x605e56015a000d51590a0c5959595a015a000d580101595a59085d5e59030d590100070700025c26071e35342a2937411f412137382f3d343935342a2937382e)))) else (if j<63 then (if j<60 then (if j<58 then 0x5953525102040c525200595602040c595500525e030d085b52075b52095e0001005d555102040c5a5500515e075b51095e59246006005a01592e60095f5e59b2 else (if j<59 then 0x6001475e56595a6009475c59cd6047b460475438600c0e455a5e83600d4459cc6047095e04085b0d4459cb60474e4e4e4e4e4e4e4e4e4e4e4e4e4e005a0c030b else 0x1f382f3d1f38393c3931393f573446080c59595a3446080d3143595c5c6660090b6000025f5e34465908005a435252035a525e52470400465154000500465138)) else (if j<61 then 0x5075a334551a160515b5a075d5459344666600134465559a160540a091d1d07070a02013446590b0d31435b5359070b2f41595a540002025f1106085d261f2d else (if j<62 then 0x3d39381f2e2c3b3c323a3939313f574447080c59595a080d595c455c6560090305050b00025f5e44470004060859525252513446025852595234460004060858 else 0x595244000406085805075a434651a26051a26054594065603f42015559a26054410a0f0207180a02404301590b0d5b5359070b595a54450002025f1106085d37))) else (if j<66 then (if j<64 then 0x595a4f150d580301595a59085d5e59015a00150d580101595a59085d5e5936344f030d4c590d110d1212182f2d00024f5c3d000406083c3f5952525251025852 else (if j<65 then 0x75b51095e590913000610272506005a014f5902040600000d0d06020b062b29094f5f5e590a0c0011022b0a0200110236344f5e56015a000d4c51590a0c5959 else 0x5b0d494a59c8604c4d130c130b005a0c030b312f595352514f726052520059567260595500525e030d085b4e52075b52095e0001005d554e5172605a5500515e)) else (if j<67 then 0x52035a525e524c4d04004b4c51540005004b4c513760014c4d5e5659b0604c4d5c59ca604c4db3604c4d5437600c0e4a4b5a5e8b60494a59c9604c4d095e0408 else (if j<68 then 0x4e46464646464646464646464646464a4a4a4a4a4a4a4a4a4a4a4a4a4a4e4e4e4e4e4e4e4e4e4e4e4e4e4e4a4a4a4a4a4a4a4a4a4a4a4a4a4a5908005a484952 else 0x604a4f5c59ca604a4fb3604a4f5437600c0e484d5a5e8b60474c59c9604a4f095e04085b0d474c59c8604a4f4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e))))) else (if j<81 then (if j<75 then (if j<72 then (if j<70 then 0x4c4a5e56494751594c4a4c4a4947594c4a5c46464646464646464646464646465908005a464b5252cf604f0400494e5154000500494e513760014a4f5e5659b0 else (if j<71 then 0x4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4c4a484652520059564846595500525e4b4952075b52095e4b495148465a5500515e075b51095e4c4a594c4a5f5e59 else 0x6038014d5e56592d5a603c094d5c5934cd60434d34b460434d543238600c0e414b5a5e318360400d4a5934cc60434d095e04085b0d4a5934cb60434d4e4e4e4e)) else (if j<73 then 0x465a5500515e075b51095e474a59474a5f5e59474a5e5644475159474a474a444759474a5c5908005a495252035a525e524d04004c515433000500424c512938 else (if j<74 then 0x4fb3604a4f5437600c0e484d5a5e8b60474c59c9604a4f095e04085b0d474c59c8604a4f474a434652520059564346595500525e464952075b52095e46495143 else 0x544c4a5949475b53594745595a544c4a4c4a4947595c4c4a5908005a464b5252cf604f0400494e5154000500494e513760014a4f5e5659b0604a4f5c59ca604a))) else (if j<78 then (if j<76 then 0x90638271b09595a0000306000000159292843095e04085b3c2b1f0d2625405923c560263d3b3c39313f2928434c4a4c4a4b49514b49514c4a4c4a55594b49 else (if j<77 then 0x42513060012928435e56590305050907141b04092928435c5984605a590204595a5e562928430300000011022928435430600c0e2726415a5e84602625405958 else 0x3d3836434720393a35334044595c233c3d383643474e4e4e4e4e4e4e4e4e4e4e4e4e4e5908005a25243f5252035a525e52292843040028274251540005002827)) else (if j<79 then 0x3735424651a36051233c3d38364347233c3d383643475559a36054233c3d383643475920393a353340445b53591e373833313e42595a54233c3d38364347233c else (if j<80 then 0xd1604f095e8f604c59d0604f4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4646464646464646464646464646233c3d38364347233c3d38364347223b3c else 0x2d3c010007073f00025c70604b5252d3604f04003533424e51549d604e513160013634434f5e5659b1604f5c59d2604fb5604f5497604d5a5e85603331404c59)))) else (if j<87 then (if j<84 then (if j<82 then 0x20629382e603b095f5e59290a020011023443b260465e56015a000d51590a0c5959595a2b1f0d580d01595a59085d5e593f3a383443dd6046030d5900000707 else (if j<83 then 0x59535251736052520059567360595500525e030d085b52075b52095e0001005d555173605a5500515e075b51095e5916000607253424603706005a0159000c21 else 0x107020011025e56015a000d51590a0c5959595a015a000d580101595a59085d5e59030d592b091e1a2a1a2d0100070700025c005a0c030b2f3e005a0c030b41)) else (if j<85 then 0x75b52095e0001005d555102040c5a5500515e075b51095e592d20111c002b2c0a1c2f03060706005a0159001a0b191a060206095f5e592b0014071a2a1a2d0e else (if j<86 then 0x4f5c59d2604fb5604f5497604d5a5e85603331404c59d1604f095e8f604c59d0604f005a0c030b5953525102040c525200595602040c595500525e030d085b52 else 0x36434c4f080c59595a080d595c4d5c6260090200030e00025f5e2b2b36434c4f70604b5252d3604f04003533424e51549d604e513160013634434f5e5659b160))) else (if j<90 then (if j<88 then 0x51a46051a46054594862602626313e474a015559a46054490a1b0a022727323f484b01590b0d5b5359070b595a544d0002025f1106085d3d3c2332313f572b2b else (if j<89 then 0x4e4e4e4e4e4e4e4e4e4e4e4e4e4e46464646464646464646464646464500041a0823232e3b4447595252525102585259524c00041a085805075a2a2a35424b4e else 0x4c4c4c4c4c4c4c4c4c4c4c4c304b5252344f334e5154334e51344f5e5659344f5c59344f344f54324d5a5e314c59344f2f4a5a5e314c59344f4e4e4e4e4e4e4e)) else (if j<91 then 0x454859161145485f5e593600140707020011021f45485e560d4551590c59595a454836c4601f45480d45592f091e00070718070245485c4c4c4c4c4c4c4c4c4c else (if j<92 then 0x5352514548020c41445252005956020c4144595500525e0d0f5b4447520f475b52015e005a0f5d55444751020c41445a5500515e0f475b5100515e5908005a01 else 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c304b5252344f334e5154334e51344f5e5659344f5c59344f344f54324d5a5e314c59344f2f4a5a5e314c59344f005a0c0b59))))))) else (if j<140 then (if j<116 then (if j<104 then (if j<98 then (if j<95 then (if j<94 then 0x3634494f0c59595a494f0d464c595c5c5e601010035f5e5c5d601019035f5e1f3634494f4e4e4e4e4e4e4e4e4e4e4e4e4e4e4c4c4c4c4c4c4c4c4c4c4c4c4c4c else 0x605459494f5e605d601a312f01494f55599960484e544b6004021212021b323001494f590d464c5b53590b444a595a54c1602d1e1e24005b0a101924253f3a1f) else (if j<96 then 0x4e4e4e4e4e4e4e4e4e4e4e1c6013000610272501085952525251494f0958525952494f1c600108580c0f5a1300060108580c0f5a1e3533484e519960484e5199 else (if j<97 then 0x4836330e181c1816252042252400101113141e1d271600101113141a252b483339313f5735353600070259595a41094506595c5c6960020c6000025f5e4e4e4e else 0x48230b1405420010111314234837381ebe601c1a17161e2142214837382f3d3339be60382e36352d3633353b3c2f170f050e171d33393a324848bd6022202937))) else (if j<101 then (if j<99 then 0x410a13133124300819282e2f2730081213263407020159003c0445065b53593535000200075a595a5411602f003702025f4141410a0806085d262d0b0514282a else (if j<100 then 0x605952525251000f071b040006042141010358525952476058161b1910051d00071317000607090024440459075a51a56051a56054596960015559a560544141 else 0x90604c59d4604f4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e46464646464646464646464646464e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e47)) else (if j<102 then 0x5252d7604f3c0300334e5154003d0400334e51326001344f5e5659576001344f5c59d6604f3c000802344f5498604d5a5e8660314c59d5604f5e60042f4a5a5e else (if j<103 then 0x605100515e592f60005a0147592d6001475f5e5903600702000e02475e56806044515939393901005959595a47ce60478c60445904600007070002475c71604b else 0x4c4c4c4c4c4c4c4c4c4c4c4c6d6059535251476f604352520059566f6043595500525e8c60005b4652a66052015e002a3c00005d5546516f60435a5500515ea6)))) else (if j<110 then (if j<107 then (if j<105 then 0x282e2a000f042829271f27191e2c2d270a082328272a22300103005959595a458260581a60595a59005d5e59458e6042592f3a0002455c4c4c4c4c4c4c4c4c4c else (if j<106 then 0x372230312f120c272c1d2b2e2634005a014559372c32000b0c310c272c1d2b2e263401455f5e592a35000e02455e568260425159273217000f141e000f042920 else 0x5953525145746052520059567460595500525e8e60005b4452a76052015e002a3500005d55445174605a5500515ea7605100515e59372c322e35372d10230a11)) else (if j<108 then 0x5498604d5a5e8660314c59d5604f5e60042f4a5a5e90604c59d4604f27320206033a2f350f050e1634272f202e311c31320f2a2f202e312937242f020708005a else (if j<109 then 0x1f4834464c4c4c4c4c4c4c4c4c4c4c4c4c4c71604b5252d7604f3c0300334e5154003d0400334e51326001344f5e5659576001344f5c59d6604f3c000802344f else 0x80234465435603c000232445a5e0d3f0d45314359580e5a0000005a030159423f3a381f48344643042f415a5e4304340045065c5b314359100b0b06423f3a38))) else (if j<113 then (if j<111 then 0x5a525e523446430300334551540044040033455135600134465e5659043b38333118410134465c590d3f0d455a590436043c595a5e5634462b0d210831000000 else (if j<112 then 0x5945580e5a0000005a030159423f2d2d381f48444743045a5e4304420132450641445c5b5945100b0b06423f2d2d381f484447593d02005a304252523d400259 else 0x40f020704183b3d40015c59450d3f0d455a590436043c595a5e564447452816162101001a3d00080244475443000803143708390242455a5e420d3f0d454144)) else (if j<114 then 0x96034000d0d06020b222e213000025f5e4f59393d02005a52523d3d40023c3f595a525e523f430300515444004404004346513a0008031437393c015e56593e else (if j<115 then 0x5f1106105dbb605748020c5f06105db76057422d1e1e24110c570f1324253f3a1f483635444f350000320338262534070259595a4f410945064c595c5c676002 else 0x6054594f6760014f55599e604e5452602c600702014f590d0d450d3f0d453332414c5b535935000032033826253400075a4a595a54020c5f06105db660571611))))) else (if j<128 then (if j<122 then (if j<119 then (if j<117 then 0x1d3f252b2a1f484c4d0d3f0d45494a593b00102b11062423184100024c4d5c456059525252514f3d410103585259524f45605840440459075a4e519e604e519e else (if j<118 then 0x5a014c4d5900370e06201f143d014c4d5f5e592802070605300702000e024c4d5e560d3f0d45494a515901330439005959595a4c4d0d0c590f5d5e5942315f17 else 0x1a43595352514c4d756052520059567560595500525e0d3f0d45005b4b4c52a86052015e003c00005d554b4c5175605a5500515ea8605100515e590037083d00)) else (if j<120 then 0x5a091e0007072d3c094006595c5c6a60020d6000025f5e222b2a300a09112f17000f070c000b0c21220a252a290009090c061f131d2c2432000b3d1f0c0b2625 else (if j<121 then 0x211941bc604337382f3d3339bf60382e3643352d364333353b3c2f170f050e171d33393a3229294337433633b960433339313f57091d002130300d0207025959 else 0x2130300200075a595a5412602c2c066012012f321a22281220210c0502025f53600806085d262d290b0514374323191905202021230b0514234337381ebf6021))) else (if j<125 then (if j<123 then 0x34000459075a51a96051a96054596a60015559a96054536013133124032b0819282e2f27032b08121326340702015900001407070228370440065b53590d2100 else (if j<124 then 0x5e592929344b896048590d1922222d00024b5c48605952525251050b0a1e051b04162500060401035852595248605832000f301f130018070006041a19256025 else 0x3106005a014b59002c061e1e29014b5f5e590814000e022929344b5e567d6026263148515900180700060431031a1a25005959595a4b7d60581560595a59005d)) else (if j<126 then 0x20708005a24242f595352514b766052520059567660595500525e8960005b4a52aa6052015e00141d1d2801005d554a5176605a5500515eaa605100515e591a else (if j<127 then 0x460d45485949580e5a0000080300000159292934484b43045a5e4304460d45485c5b59492321263d3b3c39313f292934484b180616191e35333431293709030e else 0x282833474a513e08033d40015e56594209030f0f1a07044144015c59490d5a590e5a5e56292934484b492818030000001102292934484b544708030e46495a5e)))) else (if j<134 then (if j<131 then (if j<129 then 0x4e4e4f4f4f4f4f4f4f4f4f4f4f4f4f4f4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e593d3e02005a525241084043595a525e5243440300515448000c00 else (if j<130 then 0x44590d392f3a0002475c4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4f4f4f4f4f4f4f4f4f4f4f4f4f4f4e4e4e4e4e4e4e4e4e4e4e4e else 0x5a0147592c32000b0c310c27382b2c263401475f5e59281e290702000e02475e5681604451592734340103005959595a478160581960595a59005d5e59478d60)) else (if j<132 then 0x15e00000f101730312c2a2a3500005d55465177605a5500515e50600100465b5100515e592c322e2c10230a110015181835382230312f120c27382b2c263400 else (if j<133 then 0x62f350f050e1634273b2e2f31320f2a3b2e2f29370c2b2624242f020708005a5953525147776052520059567760595500525e8d60005b465250600100465b52 else 0x585560595a00005a0e0300003d0159210b071b1c2051015906015c071e233c3d3836474b04465a5e0403020a0f2829242201065c5b444859c760474b09273202))) else (if j<137 then (if j<135 then 0x59586001474b5c5988605a591d1b60310b340234000f1034003000121730312c2a595a5e56474b1f1f290000000902474b543360000245495a5e886044485929 else (if j<136 then 0x4759060003160006070002005a434752520311120602000e02595a525e52474b0a1f230500075a0400464a515400160d0d2307020500464a51336001474b5e56 else 0x3c323a3939313f575f0010115f13141e233c3d3836484b473903383b070259595a47460d454844595c495c616010030207025f5e5e14145f1e233c3d3836484b)) else (if j<138 then 0x373833314346014755599c604654450a0c02031a1f383934324447014759460d4548445b53593903383b00075a42595a544916115f1106105d383d39382e2d3b else (if j<139 then 0x4f4f4f4f4f4f4f4f4101084043595252525147420941445852595247480108580c0f5a0d0f125a1d223b3c3735474a46519c6046519c605459474461600f191e else 0x31393f1914031407412b263c3a313f3f3a384334da60464e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4f4f4f4f4f4f)))))) else (if j<163 then (if j<151 then (if j<145 then (if j<142 then (if j<141 then 0x159345809090b3a595a00003a6000000159463e5f6041045a5e3e5f6041042f004006312d000006435c5b593f3a381f26071e232dc260382f3dc26038393c39 else 0x635595a5e56460f3b3c000802343c00080246543660370002323a602160010007020002445a5e8a6031916043595809093a0f161109393c595a000036600000) else (if j<143 then 0x91d0507023d040033003d040045513660293a603b015e5659045660000007073a010704393c2d5b603f015c598a605a592760595a5e563491605a590404 else (if j<144 then 0x70259595a433d3c09400648595c46d8604b5916000607253432370002005a52520c210200360e022c360e023e595a525e520d2105212e2e3300075a03005154 else 0x52595245a0604a51459f604a51459f604a545941686046015559459f604a54426e60470159437c60485b535936313030023b00075a595a5446d9604b3614603b))) else (if j<148 then (if j<146 then 0x6038393c3931393f5734464b091d003002070259595a34464b091e0007070a06314348595c5c6460020a6000025f5e34464b3e46604359525252513f5c604458 else (if j<147 then 0x454a540a31390a020134464b5900001407070205063143485b53590d21000200075a2f4146595a5410600002025f091106085d260b05141e232dbc60382f3dbc else 0x35f5e49464260595252525134464b56600a035852595234464b4260582560000559075a33454a519b6033454a519b60545934464b64600134464b55599b6033)) else (if j<149 then 0x5949465f600149465559ab60544c600402014946590d46435b53590b4441595a543d60025f4c601006105dba605749460c59595a49460d4643595c5c5f601010 else (if j<150 then 0x5a4649c460484b344b4c9260592e091e1a3031333400070700025c21600108595252525149460958525952494621600108580c0f5a484551ab60515b5a0f5d54 else 0x593b3e083d40294041005a01593b3e00063d40294041015f5e592e0014071a303133340702000e025e5643460d45483148495159373a04393c253c3d00595959)))) else (if j<157 then (if j<154 then (if j<152 then 0x5a0c0b43462f464759535251786052520059567860595500525e9260005b52454101005b52015e00403c00005d555178605a5500515e454101005b5100515e else (if j<153 then 0x65c5b59c760454223381403140741263c3a313f3f3a3829343f2d2d381f100b063f3c2c20191403140741373d39382e2c3b3c323a3939313f4344d460474144 else 0x171c3536312f3e3b3a090b3a222d09093a0f161109393c3d090b3a2d40595a00003b60000001596060045a5e6060040a1f2e2a2c2d1d30151a09171806020000)) else (if j<155 then 0x4393c3d57602d40015c5993605a592860595a5e56302b28230303290000000802543b60226002070623070913002300070200025a5e93605958225560391400 else (if j<156 then 0x5a0300515400160d0d23322e000f02052e31212e3407020400513b60015e565958603e091e0007073a0d121204143a383331313b2d04141904000007073a0107 else 0x4f3d3c0940064c595cd8604f5906000316262203251422280006070002005a52520412130602000e02595a525e520a1f2305322e28161621052e31212e340007))) else (if j<160 then (if j<158 then 0x514f5c60585259524fa0604e519f604e519f6054594f6860014f55599f604e546e60014f597c604c5b53593130300200075a4a595a54d9604f1460070259595a else (if j<159 then 0x60494c51593e343401033d40005959595a4d7f60581760595a59005d5e594c4f946059460d393a454800025c4e4e4e4e4e4e4e4e4e4e4e4e4e4e466059525252 else 0x594200121402000607000008131c1c27360835384144005a015942000311120602000200030e171722360b35384144015f5e594d083435000e024c4f5e564a7f)) else (if j<161 then 0x708005a474a59535251796052520059567960595500525e9460005b52ac6052015e0041131513021f1f2a35404300005d555179605a5500515eac605100515e else (if j<162 then 0x4e4e4e4e4e4e4e4e4e4e4e4e4e4809320206170c08232217222b2a300a0009112f000a252a291f1317181d2c243208083935340f1b2a293723232e3b00022f02 else 0x1b1e2e2c3b3c323a3939313f5744454b0f02003002070259595a44454b1e1a070007070a06414248595c5c636002020d2c00025f5e44454b4e4e4e4e4e4e4e4e))))) else (if j<175 then (if j<169 then (if j<166 then (if j<164 then 0x454b55599a6043444a540a390a020144454b59000160070205064142485b535928161621000200075a3f4046595a54030d2f02025f091106085d373d39381c05 else (if j<165 then 0xd1a39000236344b4f5c4160595252525144454b14190439035852595244454b4160583b38281c0559075a43444a519a6043444a519a60545944454b63600144 else 0x36344b4f5f5e593102000e0236344b4f5e567e603331484c5159130006043103005959595a36344b4f7e60581660595a59005d5e5936344b4f87603331484c59)) else (if j<167 then 0x59567a60595500525e8760005b35334a4e52ad6052015e002e1401005d5535334a4e517a605a5500515ead605100515e593106005a0136344b4f59002c0601 else (if j<168 then 0x464f4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e1006353319272a0b05131d051c1915191f2937021f00280e020708005a5953525136344b4f7a605252 else 0x3c2f40201a17010839201d1d0b1720212324393a3237362c130724252a39313f4b4c383d39382e2d3b3c323a3939313f41071c071e233c3d3836cb604447da60))) else (if j<172 then (if j<170 then 0x1596c605a5e6c60360560343533302a2f3822002425001a09171806020000065c5b594d2f38373d1e22c56001081c200e181c2b3937383501081c202d353b else (if j<171 then 0x343528133219302f2524323916160010391a1c1d32332b302f250c1d1e23322a384445090b3a140b000b092728232106093d4009090b3a3f48595a00003c6000 else 0x302a2f380000000802543c6023600e0e1a000a00010e0f20050700070200025a5e9560595846283130360900090609000e15191239243230312e000e1519262e)) else (if j<173 then 0x11128071c1e0500062339070a44450d114a60040b3a3a1400171c3536312f5a603d405b603f48015c5995605a592960595a5e5636230313032934352a1f022d else (if j<174 then 0x5a525e523a2009230538392e31342e333c00075a03005154003a001c05230538392e31342e333c07020400513c60015e565946081e1c132101011f00101c1e05 else 0x3a313f3f3a38293443b860344757490c59595a490d46595c5c60601010035f5e49592e1214022c2d2025282227300006070002005a52520412130602000e0259)))) else (if j<181 then (if j<178 then (if j<176 then 0x600108580c0f5a48515b5a0f5d48515b5a0f5d5459496060014955595b5a0f5d48544e6004020149590d465b53590b44595a543e60025f4e601006105d45263c else (if j<177 then 0x4a4534494d4304485a5e43040d31465c5b4a594a4a4a4534494d4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e2260010859525252514909585259524922 else 0x525e524d2f4403004c5154000c0033484c5100293e014d5e5659042d42014d5c590d5a590e5a5e5634494d00100234494d54000e32474b5a5e0d31464a594a4a)) else (if j<179 then 0x593a043939393901383c005959595a490d0c590f5d5e59444548ce60474b966059311e1a072a2b3004602f3300070700025c59293e02005a495252082c41595a else (if j<180 then 0x7b605a5500515eae605100515e593e083d2f603c40005a01593e0006393a3d2d603c40015f5e593101602a2b3003602f330702000e025e56460d458060444851 else 0x252324211d27313f363448344b4f44005a0c0b3f40436d604246595352517b6052520059567b60595500525e9660005b52ae6052015e002a3b3f3c00005d5551))) else (if j<184 then (if j<182 then 0x8024f5439603c00024d5a5e460d4531484c5949580e5a0000080300000159363448344b4f43044a5a5e4304340045065c5b4c59493d3b212f320f1116 else (if j<183 then 0x525e524f2f4303004e515400304404004e513960014f5e565942021f0007042f2d412d44014f5c59460d4531485a593d043c283f595a5e564f07601f1d311d32 else 0x39313f051b1c1919051e233c3d3836444749ba6049464f5735353600070259595a41094506595c5c6b60020e6000025f5e59293d02005a4b5252293d0e02595a)) else (if j<185 then 0x1b292e2c28143007281220210c0502025f54600806085db660bb6048b760422d1e1e24130f24253f3a1f483635444d49bb60484b4c383d39382e2d3b3c323a39 else (if j<186 then 0xaf605454602c60423e083d4041003e003e3b4407020159003c0445065b53593535000200075a595a5413603333373c34373b0a1f2d3038066038353e0917371a else 0x49605952525251132b29252e1e070400060441010358525952496058132b29252e07110c0006070900440459075a51af6051af6054596b60015559)))))))); (q >>> (8*(i%64))) &&& 0xff
def readToken (i : ℕ) : ℕ × ℕ := let b:=tok i; if b<96 then (b,i+1) else (96+(b-96)*256+tok (i+1),i+2)
def cert : StreamCert := ⟨1682,board,value,start,steps,readToken⟩
def active := maskPool
def stock := active.toFinset
def t0 : ℕ := 0x11f0000
def t1 : ℕ := 0x41f0000
def t2 : ℕ := 0x47c0000
def t3 : ℕ := 0x107c0000
def t4 : ℕ := 0x3e080000
def t5 : ℕ := 0x3e200000
def t6 : ℕ := 0xf8200000
def t7 : ℕ := 0xf8800000
def t8 : ℕ := 0x100003070000
def t9 : ℕ := 0x1000061c0000
def t10 : ℕ := 0x100007030000
def t11 : ℕ := 0x100007180000
def t12 : ℕ := 0x10001f000000
def t13 : ℕ := 0x1c0007000000
def t14 : ℕ := 0x201f00000000
def t15 : ℕ := 0x801f00000000
def t16 : ℕ := 0x807c00000000
def t17 : ℕ := 0x2007c00000000
def t18 : ℕ := 0x201f000000000
def t19 : ℕ := 0x7c00800000000
def t20 : ℕ := 0x7c02000000000
def t21 : ℕ := 0x801f000000000
def t22 : ℕ := 0x807c000000000
def t23 : ℕ := 0x1f002000000000
def t24 : ℕ := 0x1f008000000000
def t25 : ℕ := 0x2007c000000000
def t26 : ℕ := 0x201f0000000000
def t27 : ℕ := 0x7c008000000000
def t28 : ℕ := 0x7c020000000000
def t29 : ℕ := 0x8000000c1c0000
def t30 : ℕ := 0x80000018700000
def t31 : ℕ := 0x8000001c0c0000
def t32 : ℕ := 0x8000001c600000
def t33 : ℕ := 0x8000001f000000
def t34 : ℕ := 0x8000007c000000
def t35 : ℕ := 0x80080038200000
def t36 : ℕ := 0x800c001c000000
def t37 : ℕ := 0x801c0003000000
def t38 : ℕ := 0x801c0018000000
def t39 : ℕ := 0x801f0000000000
def t40 : ℕ := 0xc000000e080000
def t41 : ℕ := 0xc008000c080000
def t42 : ℕ := 0xc0080018200000
def t43 : ℕ := 0xe000001c000000
def t44 : ℕ := 0xf0020008000000
def t45 : ℕ := 0xf0080008000000
def t46 : ℕ := 0x100600700000000
def t47 : ℕ := 0x100c01c00000000
def t48 : ℕ := 0x100e00300000000
def t49 : ℕ := 0x100e01800000000
def t50 : ℕ := 0x103e00000000000
def t51 : ℕ := 0x401801c00000000
def t52 : ℕ := 0x403007000000000
def t53 : ℕ := 0x403800c00000000
def t54 : ℕ := 0x403806000000000
def t55 : ℕ := 0x403e00000000000
def t56 : ℕ := 0x40f800000000000
def t57 : ℕ := 0x607002000000000
def t58 : ℕ := 0xc01c00800000000
def t59 : ℕ := 0xe01800800000000
def t60 : ℕ := 0xe03002000000000
def t61 : ℕ := 0x1006007000000000
def t62 : ℕ := 0x100c01c000000000
def t63 : ℕ := 0x100e003000000000
def t64 : ℕ := 0x100e018000000000
def t65 : ℕ := 0x100f800000000000
def t66 : ℕ := 0x103e000000000000
def t67 : ℕ := 0x181c008000000000
def t68 : ℕ := 0x3007002000000000
def t69 : ℕ := 0x3806002000000000
def t70 : ℕ := 0x380c008000000000
def t71 : ℕ := 0x3e01000000000000
def t72 : ℕ := 0x3e04000000000000
def t73 : ℕ := 0x401801c000000000
def t74 : ℕ := 0x4030070000000000
def t75 : ℕ := 0x403800c000000000
def t76 : ℕ := 0x4038060000000000
def t77 : ℕ := 0x403e000000000000
def t78 : ℕ := 0x40f8000000000000
def t79 : ℕ := 0x6070020000000000
def t80 : ℕ := 0xc01c008000000000
def t81 : ℕ := 0xe018008000000000
def t82 : ℕ := 0xe030020000000000
def t83 : ℕ := 0xf804000000000000
def t84 : ℕ := 0xf810000000000000
def t85 : ℕ := 0x10000000030700000
def t86 : ℕ := 0x10000000070300000
def t87 : ℕ := 0x1000000007c000000
def t88 : ℕ := 0x100400000e0800000
def t89 : ℕ := 0x10060000070000000
def t90 : ℕ := 0x10060070000000000
def t91 : ℕ := 0x10070020020000000
def t92 : ℕ := 0x100c01c0000000000
def t93 : ℕ := 0x100e000000c000000
def t94 : ℕ := 0x100e0000060000000
def t95 : ℕ := 0x100e0030000000000
def t96 : ℕ := 0x100e0180000000000
def t97 : ℕ := 0x100f8000000000000
def t98 : ℕ := 0x18000000038200000
def t99 : ℕ := 0x18040000030200000
def t100 : ℕ := 0x18040000060800000
def t101 : ℕ := 0x18060020020000000
def t102 : ℕ := 0x180c0080008000000
def t103 : ℕ := 0x180c0080020000000
def t104 : ℕ := 0x1c000000070000000
def t105 : ℕ := 0x1e010000020000000
def t106 : ℕ := 0x1e040000020000000
def t107 : ℕ := 0x20300e00000000000
def t108 : ℕ := 0x20603800000000000
def t109 : ℕ := 0x20700600000000000
def t110 : ℕ := 0x20703000000000000
def t111 : ℕ := 0x21f00000000000000
def t112 : ℕ := 0x80c03800000000000
def t113 : ℕ := 0x8180e000000000000
def t114 : ℕ := 0x81c01800000000000
def t115 : ℕ := 0x81c0c000000000000
def t116 : ℕ := 0x81f00000000000000
def t117 : ℕ := 0x87c00000000000000
def t118 : ℕ := 0xc3804000000000000
def t119 : ℕ := 0x180e01000000000000
def t120 : ℕ := 0x1c0c01000000000000
def t121 : ℕ := 0x1c1804000000000000
def t122 : ℕ := 0x20300e000000000000
def t123 : ℕ := 0x206038000000000000
def t124 : ℕ := 0x207006000000000000
def t125 : ℕ := 0x207030000000000000
def t126 : ℕ := 0x207c00000000000000
def t127 : ℕ := 0x21f000000000000000
def t128 : ℕ := 0x30e010000000000000
def t129 : ℕ := 0x603804000000000000
def t130 : ℕ := 0x703004000000000000
def t131 : ℕ := 0x706010000000000000
def t132 : ℕ := 0x7c0800000000000000
def t133 : ℕ := 0x7c2000000000000000
def t134 : ℕ := 0x80c038000000000000
def t135 : ℕ := 0x80e010000080000000
def t136 : ℕ := 0x8180e0000000000000
def t137 : ℕ := 0x81c000000030000000
def t138 : ℕ := 0x81c018000000000000
def t139 : ℕ := 0x81c0c0000000000000
def t140 : ℕ := 0x81f000000000000000
def t141 : ℕ := 0xc000000000e0800000
def t142 : ℕ := 0xc080000000c0800000
def t143 : ℕ := 0xc0c010000080000000
def t144 : ℕ := 0xc18040000020000000
def t145 : ℕ := 0xc18040000080000000
def t146 : ℕ := 0xf02000000080000000
def t147 : ℕ := 0xf08000000080000000
def t148 : ℕ := 0x1060700000000000000
def t149 : ℕ := 0x10c1c00000000000000
def t150 : ℕ := 0x10e0300000000000000
def t151 : ℕ := 0x10e1800000000000000
def t152 : ℕ := 0x13e0000000000000000
def t153 : ℕ := 0x4181c00000000000000
def t154 : ℕ := 0x4307000000000000000
def t155 : ℕ := 0x4380c00000000000000
def t156 : ℕ := 0x4386000000000000000
def t157 : ℕ := 0x43e0000000000000000
def t158 : ℕ := 0x4f80000000000000000
def t159 : ℕ := 0x6702000000000000000
def t160 : ℕ := 0xc1c0800000000000000
def t161 : ℕ := 0xe180800000000000000
def t162 : ℕ := 0xe302000000000000000
def t163 : ℕ := 0x10607000000000000000
def t164 : ℕ := 0x10c1c000000000000000
def t165 : ℕ := 0x10e000000000c0000000
def t166 : ℕ := 0x10e03000000000000000
def t167 : ℕ := 0x10e18000000000000000
def t168 : ℕ := 0x10f80000000000000000
def t169 : ℕ := 0x18c08000000080000000
def t170 : ℕ := 0x30702000000000000000
def t171 : ℕ := 0x38602000000000000000
def t172 : ℕ := 0x38c08000000000000000
def t173 : ℕ := 0x3e100000000000000000
def t174 : ℕ := 0x3e400000000000000000
def t175 : ℕ := 0x400100000000f0000000
def t176 : ℕ := 0x408000000000c0c00000
def t177 : ℕ := 0x408000000000f0000000
def t178 : ℕ := 0x4080c0000000c0000000
def t179 : ℕ := 0x4081c000000080000000
def t180 : ℕ := 0x40e000000000c0000000
def t181 : ℕ := 0x600000000000e0800000
def t182 : ℕ := 0xc0c08000000080000000
def t183 : ℕ := 0xe00000000000e0000000
def t184 : ℕ := 0xe0808000000080000000
def t185 : ℕ := 0xf8000000000080000000
def t186 : ℕ := 0xf8400000000000000000
def t187 : ℕ := 0x1030e0000000000000000
def t188 : ℕ := 0x106380000000000000000
def t189 : ℕ := 0x107060000000000000000
def t190 : ℕ := 0x107300000000000000000
def t191 : ℕ := 0x11f000000000000000000
def t192 : ℕ := 0x40c380000000000000000
def t193 : ℕ := 0x418e00000000000000000
def t194 : ℕ := 0x41c180000000000000000
def t195 : ℕ := 0x41cc00000000000000000
def t196 : ℕ := 0x41f000000000000000000
def t197 : ℕ := 0x47c000000000000000000
def t198 : ℕ := 0x638400000000000000000
def t199 : ℕ := 0xc0e100000000000000000
def t200 : ℕ := 0xe0c100000000000000000
def t201 : ℕ := 0xe18400000000000000000
def t202 : ℕ := 0x1030e00000000000000000
def t203 : ℕ := 0x10608000000000c0000000
def t204 : ℕ := 0x10700000000000c0000000
def t205 : ℕ := 0x1070600000000000000000
def t206 : ℕ := 0x107c000000000000000000
def t207 : ℕ := 0x18e0000000000080000000
def t208 : ℕ := 0x3038400000000000000000
def t209 : ℕ := 0x3830400000000000000000
def t210 : ℕ := 0x3860000000000080000000
def t211 : ℕ := 0x3e08000000000000000000
def t212 : ℕ := 0x3e20000000000000000000
def t213 : ℕ := 0x40c08000000000c0000000
def t214 : ℕ := 0xc0e0000000000080000000
def t215 : ℕ := 0xe0c0000000000080000000
def t216 : ℕ := 0xf820000000000000000000
def t217 : ℕ := 0xf880000000000000000000
def t218 : ℕ := 0x10307000000000000000000
def t219 : ℕ := 0x1061c000000000000000000
def t220 : ℕ := 0x10703000000000000000000
def t221 : ℕ := 0x10718000000000000000000
def t222 : ℕ := 0x11f00000000000000000000
def t223 : ℕ := 0x30000000000000000000107
def t224 : ℕ := 0x30700000000000000000001
def t225 : ℕ := 0x40c1c000000000000000000
def t226 : ℕ := 0x41870000000000000000000
def t227 : ℕ := 0x41c0c000000000000000000
def t228 : ℕ := 0x41c60000000000000000000
def t229 : ℕ := 0x41f00000000000000000000
def t230 : ℕ := 0x47c00000000000000000000
def t231 : ℕ := 0x61c00000000000000000001
def t232 : ℕ := 0x63820000000000000000000
def t233 : ℕ := 0x70000000000000000000103
def t234 : ℕ := 0x70300000000000000000001
def t235 : ℕ := 0x71800000000000000000001
def t236 : ℕ := 0x8000000000000000000003e
def t237 : ℕ := 0x80000000000000000000c0e
def t238 : ℕ := 0x80000000000000000000e0c
def t239 : ℕ := 0xc000000000000000000041c
def t240 : ℕ := 0xc080000000000000000000e
def t241 : ℕ := 0xc0e08000000000000000000
def t242 : ℕ := 0xc1c00000000000000000004
def t243 : ℕ := 0xe080000000000000000000c
def t244 : ℕ := 0xe0c08000000000000000000
def t245 : ℕ := 0xe1820000000000000000000
def t246 : ℕ := 0x103070000000000000000000
def t247 : ℕ := 0x107030000000000000000000
def t248 : ℕ := 0x107c00000000000000000000
def t249 : ℕ := 0x180000000000000000000107
def t250 : ℕ := 0x18200000000000000000000e
def t251 : ℕ := 0x187000000000000000000004
def t252 : ℕ := 0x18e080000000000000000000
def t253 : ℕ := 0x1c0000000000000000000106
def t254 : ℕ := 0x1c000000000000000000040c
def t255 : ℕ := 0x1c0c00000000000000000004
def t256 : ℕ := 0x1c6000000000000000000004
def t257 : ℕ := 0x1f0000000000000000000001
def t258 : ℕ := 0x1f0000000000000000000004
def t259 : ℕ := 0x20000000000000000000003e
def t260 : ℕ := 0x2000000000000000000000f8
def t261 : ℕ := 0x200000000000000000000638
def t262 : ℕ := 0x200000000000000000000e18
def t263 : ℕ := 0x200000000000000000003038
def t264 : ℕ := 0x200000000000000000003830
def t265 : ℕ := 0x300000000000000000001070
def t266 : ℕ := 0x302000000000000000000038
def t267 : ℕ := 0x303820000000000000000000
def t268 : ℕ := 0x307000000000000000000010
def t269 : ℕ := 0x382000000000000000000006
def t270 : ℕ := 0x382000000000000000000030
def t271 : ℕ := 0x383020000000000000000000
def t272 : ℕ := 0x386080000000000000000000
def t273 : ℕ := 0x3e0800000000000000000000
def t274 : ℕ := 0x3e2000000000000000000000
def t275 : ℕ := 0x60000000000000000000041c
def t276 : ℕ := 0x608000000000000000000038
def t277 : ℕ := 0x700000000000000000000418
def t278 : ℕ := 0x700000000000000000001030
def t279 : ℕ := 0x703000000000000000000010
def t280 : ℕ := 0x7c0000000000000000000004
def t281 : ℕ := 0x7c0000000000000000000010
def t282 : ℕ := 0x8000000000000000000000f8
def t283 : ℕ := 0x8000000000000000000018e0
def t284 : ℕ := 0x800000000000000000003860
def t285 : ℕ := 0x80000000000000000000c0e0
def t286 : ℕ := 0x80000000000000000000e0c0
def t287 : ℕ := 0xc080000000000000000000e0
def t288 : ℕ := 0xc0e080000000000000000000
def t289 : ℕ := 0xe08000000000000000000018
def t290 : ℕ := 0xe080000000000000000000c0
def t291 : ℕ := 0xe0c080000000000000000000
def t292 : ℕ := 0xf82000000000000000000000
def t293 : ℕ := 0xf88000000000000000000000
def lookup (i : ℕ) : List ℕ := (if i<48 then (if i<24 then (if i<12 then (if i<6 then (if i<3 then (if i<1 then [t223,t224,t231,t233,t234,t235,t249,t257] else (if i<2 then [t223,t233,t236,t237,t240,t249,t250,t253,t259,t269] else [t223,t236,t237,t238,t239,t240,t242,t243,t249,t250,t251,t253,t254,t255,t256,t258,t259,t269,t275,t280])) else (if i<4 then [t236,t237,t238,t239,t240,t243,t250,t254,t259,t260,t261,t262,t263,t266,t275,t276,t277,t282,t289] else (if i<5 then [t236,t239,t259,t260,t261,t262,t263,t264,t265,t266,t268,t270,t275,t276,t277,t278,t279,t281,t282,t289] else [t236,t259,t260,t261,t263,t264,t265,t266,t270,t276,t278,t282,t283,t284,t285,t287]))) else (if i<9 then (if i<7 then [t260,t265,t282,t283,t284,t285,t286,t287,t290] else (if i<8 then [t260,t282,t283,t285,t286,t287,t290] else [t223,t233,t249,t253])) else (if i<10 then [t238,t261,t262] else (if i<11 then [t237,t238,t239,t254,t261,t262,t275,t277] else [t237,t238,t262,t264,t283,t284])))) else (if i<18 then (if i<15 then (if i<13 then [t263,t264,t265,t278,t283,t284] else (if i<14 then [t263,t264,t284,t286] else [t285,t286])) else (if i<16 then [t285,t286] else (if i<17 then [t0,t1,t8,t10] else [t0,t1,t8,t10]))) else (if i<21 then (if i<19 then [t0,t1,t2,t3,t8,t9,t29,t31] else (if i<20 then [t0,t1,t2,t3,t4,t9,t11,t29,t31,t40,t41] else [t0,t1,t2,t3,t9,t11,t29,t30,t85,t86])) else (if i<22 then [t2,t3,t5,t6,t30,t32,t35,t42,t85,t86,t98,t99] else (if i<23 then [t2,t3,t30,t32,t85,t176] else [t7,t88,t100,t141,t142,t176,t181]))))) else (if i<36 then (if i<30 then (if i<27 then (if i<25 then [t0,t8,t10,t11,t12,t13,t33,t37] else (if i<26 then [t4,t5,t8,t9,t10,t11,t12,t13,t33,t37,t40] else [t1,t2,t4,t5,t9,t10,t11,t12,t13,t29,t31,t32,t33,t34,t36,t40,t41,t43,t87,t93])) else (if i<28 then [t4,t5,t6,t7,t12,t29,t30,t31,t32,t33,t34,t35,t36,t38,t40,t41,t42,t43,t44,t45,t87,t93,t98,t102] else (if i<29 then [t3,t4,t5,t6,t7,t12,t30,t31,t32,t33,t34,t35,t36,t38,t42,t43,t85,t86,t87,t89,t98,t99,t104,t137,t175,t177] else [t4,t5,t6,t7,t34,t35,t85,t86,t87,t88,t89,t91,t94,t98,t99,t100,t101,t103,t104,t105,t106,t137,t141,t144,t175,t177,t181,t183]))) else (if i<33 then (if i<31 then [t6,t7,t34,t86,t87,t88,t89,t94,t100,t104,t141,t142,t165,t175,t176,t177,t178,t180,t181,t183,t203,t204,t213] else (if i<32 then [t6,t7,t88,t135,t141,t142,t143,t145,t146,t147,t165,t169,t175,t176,t177,t178,t179,t180,t181,t182,t183,t184,t185,t203,t204,t207,t210,t213,t214,t215] else [t14,t15,t46,t48])) else (if i<34 then [t14,t15,t46,t48] else (if i<35 then [t14,t15,t16,t17,t46,t47,t51,t53] else [t14,t15,t16,t17,t19,t47,t49,t51,t53,t58,t59])))) else (if i<42 then (if i<39 then (if i<37 then [t14,t15,t16,t17,t18,t21,t47,t49,t51,t52,t61,t63] else (if i<38 then [t16,t17,t18,t20,t21,t23,t52,t54,t57,t60,t61,t63,t68,t69] else [t16,t17,t18,t21,t22,t25,t52,t54,t61,t62,t73,t75])) else (if i<40 then [t18,t21,t22,t24,t25,t27,t62,t64,t67,t70,t73,t75,t80,t81] else (if i<41 then [t18,t21,t22,t25,t26,t39,t62,t64,t73,t74,t90,t95] else [t22,t25,t26,t28,t39,t44,t74,t76,t79,t82,t90,t91,t95,t101]))) else (if i<45 then (if i<43 then [t13,t22,t25,t26,t36,t37,t38,t39,t74,t76,t90,t92] else (if i<44 then [t13,t26,t35,t36,t37,t38,t39,t41,t42,t45,t92,t96,t102,t103] else [t8,t9,t10,t11,t12,t13,t26,t37,t38,t39,t92,t96])) else (if i<46 then [t14,t46,t48,t49,t50,t55,t107,t109] else (if i<47 then [t19,t20,t46,t47,t48,t49,t50,t55,t58,t107,t109] else [t15,t16,t19,t20,t47,t48,t49,t50,t51,t53,t54,t55,t56,t58,t59,t65,t107,t108,t112,t114])))))) else (if i<72 then (if i<60 then (if i<54 then (if i<51 then (if i<49 then [t19,t20,t23,t24,t50,t51,t52,t53,t54,t55,t56,t57,t58,t59,t60,t65,t68,t71,t108,t110,t112,t114,t119,t120] else (if i<50 then [t17,t18,t19,t20,t23,t24,t50,t52,t53,t54,t55,t56,t57,t60,t61,t63,t64,t65,t66,t68,t69,t77,t108,t110,t112,t113,t122,t124] else [t19,t20,t23,t24,t27,t28,t56,t57,t61,t62,t63,t64,t65,t66,t67,t68,t69,t70,t72,t77,t80,t83,t113,t115,t118,t121,t122,t124,t129,t130])) else (if i<52 then [t21,t22,t23,t24,t27,t28,t56,t62,t63,t64,t65,t66,t67,t70,t73,t75,t76,t77,t78,t80,t81,t97,t113,t115,t122,t123,t134,t138] else (if i<53 then [t23,t24,t27,t28,t44,t45,t66,t67,t73,t74,t75,t76,t77,t78,t79,t80,t81,t82,t84,t91,t97,t105,t123,t125,t128,t131,t134,t135,t138,t143] else [t25,t26,t27,t28,t43,t44,t45,t66,t74,t75,t76,t77,t78,t79,t82,t89,t90,t91,t93,t94,t95,t96,t97,t101,t123,t125,t134,t136]))) else (if i<57 then (if i<55 then [t27,t28,t40,t41,t42,t43,t44,t45,t78,t79,t88,t89,t90,t91,t92,t93,t94,t95,t96,t97,t99,t100,t101,t102,t103,t106,t136,t139,t144,t145] else (if i<56 then [t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44,t45,t78,t92,t93,t94,t95,t96,t97,t102,t103,t136,t139] else [t46,t47,t48,t49,t50,t107,t109,t110,t111,t116,t148,t150])) else (if i<58 then [t57,t59,t60,t71,t72,t107,t108,t109,t110,t111,t116,t119,t148,t150] else (if i<59 then [t51,t52,t53,t54,t55,t56,t57,t58,t59,t60,t71,t72,t108,t109,t110,t111,t112,t114,t115,t116,t117,t119,t120,t126,t148,t149,t153,t155] else [t58,t59,t60,t67,t69,t70,t71,t72,t83,t84,t111,t112,t113,t114,t115,t116,t117,t118,t119,t120,t121,t126,t129,t132,t149,t151,t153,t155,t160,t161])))) else (if i<66 then (if i<63 then (if i<61 then [t61,t62,t63,t64,t65,t66,t67,t68,t69,t70,t71,t72,t83,t84,t111,t113,t114,t115,t116,t117,t118,t121,t122,t124,t125,t126,t127,t129,t130,t140,t149,t151,t153,t154,t163,t166] else (if i<62 then [t68,t69,t70,t71,t72,t79,t81,t82,t83,t84,t105,t106,t117,t118,t122,t123,t124,t125,t126,t127,t128,t129,t130,t131,t133,t135,t140,t146,t154,t156,t159,t162,t163,t166,t170,t171] else [t73,t74,t75,t76,t77,t78,t79,t80,t81,t82,t83,t84,t104,t105,t106,t117,t123,t124,t125,t126,t127,t128,t131,t134,t135,t137,t138,t139,t140,t143,t154,t156,t163,t164,t178,t179])) else (if i<64 then [t80,t81,t82,t83,t84,t98,t99,t100,t101,t102,t103,t104,t105,t106,t127,t128,t134,t135,t136,t137,t138,t139,t140,t142,t143,t144,t145,t147,t164,t167,t169,t172,t178,t179,t182,t184] else (if i<65 then [t85,t86,t87,t88,t89,t90,t91,t92,t93,t94,t95,t96,t97,t98,t99,t100,t101,t102,t103,t104,t105,t106,t127,t136,t137,t138,t139,t140,t144,t145,t164,t167,t175,t179] else [t107,t108,t109,t110,t111,t148,t150,t151,t152,t157,t187,t189]))) else (if i<69 then (if i<67 then [t118,t120,t121,t132,t133,t148,t149,t150,t151,t152,t157,t160,t187,t189] else (if i<68 then [t112,t113,t114,t115,t116,t117,t118,t119,t120,t121,t132,t133,t149,t150,t151,t152,t153,t155,t156,t157,t158,t160,t161,t168,t187,t188,t192,t194] else [t119,t120,t121,t128,t130,t131,t132,t133,t146,t147,t152,t153,t154,t155,t156,t157,t158,t159,t160,t161,t162,t168,t170,t173,t188,t190,t192,t194,t199,t200])) else (if i<70 then [t122,t123,t124,t125,t126,t127,t128,t129,t130,t131,t132,t133,t146,t147,t152,t154,t155,t156,t157,t158,t159,t162,t163,t165,t166,t167,t168,t170,t171,t180,t188,t190,t192,t193,t202,t205] else (if i<71 then [t129,t130,t131,t132,t133,t141,t142,t143,t144,t145,t146,t147,t158,t159,t163,t164,t165,t166,t167,t168,t169,t170,t171,t172,t174,t180,t182,t186,t193,t195,t198,t201,t202,t205,t208,t209] else [t134,t135,t136,t137,t138,t139,t140,t141,t142,t143,t144,t145,t146,t147,t158,t164,t165,t166,t167,t168,t169,t172,t176,t177,t178,t179,t180,t182,t184,t193,t195,t202,t203,t213]))))) else (if i<84 then (if i<78 then (if i<75 then (if i<73 then [t148,t149,t150,t151,t152,t187,t189,t190,t191,t196,t218,t220] else (if i<74 then [t159,t161,t162,t173,t174,t187,t188,t189,t190,t191,t196,t199,t218,t220] else [t153,t154,t155,t156,t157,t158,t159,t160,t161,t162,t173,t174,t188,t189,t190,t191,t192,t194,t195,t196,t197,t199,t200,t206,t218,t219,t225,t227])) else (if i<76 then [t160,t161,t162,t169,t171,t172,t173,t174,t185,t186,t191,t192,t193,t194,t195,t196,t197,t198,t199,t200,t201,t206,t208,t211,t219,t221,t225,t227,t241,t244] else (if i<77 then [t163,t164,t165,t166,t167,t168,t169,t170,t171,t172,t173,t174,t185,t186,t191,t193,t194,t195,t196,t197,t198,t201,t202,t204,t205,t206,t208,t209,t219,t221,t225,t226,t246,t247] else [t170,t171,t172,t173,t174,t181,t183,t184,t185,t186,t197,t198,t202,t203,t204,t205,t206,t207,t208,t209,t210,t212,t214,t216,t226,t228,t232,t245,t246,t247,t267,t271]))) else (if i<81 then (if i<79 then [t175,t176,t177,t178,t179,t180,t181,t182,t183,t184,t185,t186,t197,t203,t204,t205,t206,t207,t210,t213,t214,t215,t226,t228,t246] else (if i<80 then [t182,t183,t184,t185,t186,t207,t213,t214,t215,t217,t252,t272,t288,t291] else [t187,t188,t189,t190,t191,t218,t220,t221,t222,t224,t229,t234])) else (if i<82 then [t198,t200,t201,t211,t212,t218,t219,t220,t221,t222,t224,t229,t234,t241] else (if i<83 then [t192,t193,t194,t195,t196,t197,t198,t199,t200,t201,t211,t212,t219,t220,t221,t222,t224,t225,t227,t228,t229,t230,t231,t241,t242,t244,t248,t255] else [t199,t200,t201,t207,t209,t210,t211,t212,t216,t217,t222,t225,t226,t227,t228,t229,t230,t231,t232,t235,t240,t241,t242,t243,t244,t245,t248,t255,t267,t273])))) else (if i<90 then (if i<87 then (if i<85 then [t202,t203,t204,t205,t206,t207,t208,t209,t210,t211,t212,t216,t217,t222,t226,t227,t228,t229,t230,t231,t232,t235,t242,t245,t246,t247,t248,t251,t267,t268,t271,t279] else (if i<86 then [t208,t209,t210,t211,t212,t215,t216,t217,t230,t232,t246,t247,t248,t250,t251,t252,t256,t266,t267,t268,t269,t270,t271,t272,t274,t279,t288,t292] else [t213,t214,t215,t216,t217,t230,t247,t248,t251,t252,t256,t268,t272,t288,t291])) else (if i<88 then [t214,t215,t216,t217,t252,t276,t287,t288,t289,t290,t291,t293] else (if i<89 then [t218,t219,t220,t221,t222,t223,t224,t233,t234,t235,t257,t258] else [t223,t224,t231,t232,t233,t234,t235,t243,t244,t245,t257,t258,t273,t274]))) else (if i<93 then (if i<91 then [t225,t226,t227,t228,t229,t230,t231,t232,t233,t234,t235,t239,t240,t241,t242,t243,t244,t245,t253,t254,t255,t256,t257,t258,t273,t274,t280,t281] else (if i<92 then [t236,t237,t238,t239,t240,t241,t242,t243,t244,t245,t249,t250,t251,t252,t253,t254,t255,t256,t257,t258,t269,t270,t271,t272,t273,t274,t280,t281,t292,t293] else [t246,t247,t248,t249,t250,t251,t252,t253,t254,t255,t256,t257,t258,t265,t266,t267,t268,t269,t270,t271,t272,t273,t274,t277,t278,t279,t280,t281,t292,t293])) else (if i<94 then [t259,t260,t261,t262,t263,t264,t265,t266,t267,t268,t269,t270,t271,t272,t273,t274,t275,t276,t277,t278,t279,t280,t281,t289,t290,t291,t292,t293] else (if i<95 then [t275,t276,t277,t278,t279,t280,t281,t287,t288,t289,t290,t291,t292,t293] else [t282,t283,t284,t285,t286,t287,t288,t289,t290,t291,t292,t293])))))))
def rowOK (i : ℕ) : Bool := decide ((lookup i).Nodup ∧ (lookup i).toFinset = (active.filter (fun t => t.testBit i)).toFinset)
def ok (j : ℕ) := streamOK cert lookup 96 j
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck0 : verifyRange ok 0 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck20 : verifyRange ok 20 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck40 : verifyRange ok 40 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck60 : verifyRange ok 60 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck80 : verifyRange ok 80 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck100 : verifyRange ok 100 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck120 : verifyRange ok 120 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck140 : verifyRange ok 140 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck160 : verifyRange ok 160 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck180 : verifyRange ok 180 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck200 : verifyRange ok 200 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck220 : verifyRange ok 220 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck240 : verifyRange ok 240 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck260 : verifyRange ok 260 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck280 : verifyRange ok 280 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck300 : verifyRange ok 300 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck320 : verifyRange ok 320 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck340 : verifyRange ok 340 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck360 : verifyRange ok 360 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck380 : verifyRange ok 380 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck400 : verifyRange ok 400 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck420 : verifyRange ok 420 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck440 : verifyRange ok 440 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck460 : verifyRange ok 460 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck480 : verifyRange ok 480 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck500 : verifyRange ok 500 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck520 : verifyRange ok 520 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck540 : verifyRange ok 540 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck560 : verifyRange ok 560 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck580 : verifyRange ok 580 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck600 : verifyRange ok 600 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck620 : verifyRange ok 620 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck640 : verifyRange ok 640 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck660 : verifyRange ok 660 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck680 : verifyRange ok 680 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck700 : verifyRange ok 700 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck720 : verifyRange ok 720 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck740 : verifyRange ok 740 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck760 : verifyRange ok 760 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck780 : verifyRange ok 780 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck800 : verifyRange ok 800 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck820 : verifyRange ok 820 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck840 : verifyRange ok 840 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck860 : verifyRange ok 860 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck880 : verifyRange ok 880 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck900 : verifyRange ok 900 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck920 : verifyRange ok 920 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck940 : verifyRange ok 940 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck960 : verifyRange ok 960 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck980 : verifyRange ok 980 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1000 : verifyRange ok 1000 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1020 : verifyRange ok 1020 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1040 : verifyRange ok 1040 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1060 : verifyRange ok 1060 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1080 : verifyRange ok 1080 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1100 : verifyRange ok 1100 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1120 : verifyRange ok 1120 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1140 : verifyRange ok 1140 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1160 : verifyRange ok 1160 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1180 : verifyRange ok 1180 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1200 : verifyRange ok 1200 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1220 : verifyRange ok 1220 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1240 : verifyRange ok 1240 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1260 : verifyRange ok 1260 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1280 : verifyRange ok 1280 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1300 : verifyRange ok 1300 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1320 : verifyRange ok 1320 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1340 : verifyRange ok 1340 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1360 : verifyRange ok 1360 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1380 : verifyRange ok 1380 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1400 : verifyRange ok 1400 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1420 : verifyRange ok 1420 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1440 : verifyRange ok 1440 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1460 : verifyRange ok 1460 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1480 : verifyRange ok 1480 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1500 : verifyRange ok 1500 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1520 : verifyRange ok 1520 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1540 : verifyRange ok 1540 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1560 : verifyRange ok 1560 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1580 : verifyRange ok 1580 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1600 : verifyRange ok 1600 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1620 : verifyRange ok 1620 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1640 : verifyRange ok 1640 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1660 : verifyRange ok 1660 20 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okcheck1680 : verifyRange ok 1680 2 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck0 : verifyRange rowOK 0 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck4 : verifyRange rowOK 4 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck8 : verifyRange rowOK 8 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck12 : verifyRange rowOK 12 4 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck16 : verifyRange rowOK 16 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck20 : verifyRange rowOK 20 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck24 : verifyRange rowOK 24 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck28 : verifyRange rowOK 28 4 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck32 : verifyRange rowOK 32 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck36 : verifyRange rowOK 36 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck40 : verifyRange rowOK 40 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck44 : verifyRange rowOK 44 4 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck48 : verifyRange rowOK 48 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck52 : verifyRange rowOK 52 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck56 : verifyRange rowOK 56 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck60 : verifyRange rowOK 60 4 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck64 : verifyRange rowOK 64 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck68 : verifyRange rowOK 68 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck72 : verifyRange rowOK 72 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck76 : verifyRange rowOK 76 4 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck80 : verifyRange rowOK 80 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck84 : verifyRange rowOK 84 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck88 : verifyRange rowOK 88 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOKcheck92 : verifyRange rowOK 92 4 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry SphinxSeed SphinxSeed.BitStream Finset
theorem allok (i: ℕ) (hin : i < 1682) : ok i = true := (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 0 20 okcheck0) (range_result _ 20 20 okcheck20)) (KnechtGeometry.joinCoverage (range_result _ 40 20 okcheck40) (KnechtGeometry.joinCoverage (range_result _ 60 20 okcheck60) (range_result _ 80 20 okcheck80)))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 100 20 okcheck100) (range_result _ 120 20 okcheck120)) (KnechtGeometry.joinCoverage (range_result _ 140 20 okcheck140) (KnechtGeometry.joinCoverage (range_result _ 160 20 okcheck160) (range_result _ 180 20 okcheck180))))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 200 20 okcheck200) (range_result _ 220 20 okcheck220)) (KnechtGeometry.joinCoverage (range_result _ 240 20 okcheck240) (KnechtGeometry.joinCoverage (range_result _ 260 20 okcheck260) (range_result _ 280 20 okcheck280)))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 300 20 okcheck300) (KnechtGeometry.joinCoverage (range_result _ 320 20 okcheck320) (range_result _ 340 20 okcheck340))) (KnechtGeometry.joinCoverage (range_result _ 360 20 okcheck360) (KnechtGeometry.joinCoverage (range_result _ 380 20 okcheck380) (range_result _ 400 20 okcheck400)))))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 420 20 okcheck420) (range_result _ 440 20 okcheck440)) (KnechtGeometry.joinCoverage (range_result _ 460 20 okcheck460) (KnechtGeometry.joinCoverage (range_result _ 480 20 okcheck480) (range_result _ 500 20 okcheck500)))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 520 20 okcheck520) (range_result _ 540 20 okcheck540)) (KnechtGeometry.joinCoverage (range_result _ 560 20 okcheck560) (KnechtGeometry.joinCoverage (range_result _ 580 20 okcheck580) (range_result _ 600 20 okcheck600))))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 620 20 okcheck620) (range_result _ 640 20 okcheck640)) (KnechtGeometry.joinCoverage (range_result _ 660 20 okcheck660) (KnechtGeometry.joinCoverage (range_result _ 680 20 okcheck680) (range_result _ 700 20 okcheck700)))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 720 20 okcheck720) (KnechtGeometry.joinCoverage (range_result _ 740 20 okcheck740) (range_result _ 760 20 okcheck760))) (KnechtGeometry.joinCoverage (range_result _ 780 20 okcheck780) (KnechtGeometry.joinCoverage (range_result _ 800 20 okcheck800) (range_result _ 820 20 okcheck820))))))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 840 20 okcheck840) (range_result _ 860 20 okcheck860)) (KnechtGeometry.joinCoverage (range_result _ 880 20 okcheck880) (KnechtGeometry.joinCoverage (range_result _ 900 20 okcheck900) (range_result _ 920 20 okcheck920)))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 940 20 okcheck940) (range_result _ 960 20 okcheck960)) (KnechtGeometry.joinCoverage (range_result _ 980 20 okcheck980) (KnechtGeometry.joinCoverage (range_result _ 1000 20 okcheck1000) (range_result _ 1020 20 okcheck1020))))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 1040 20 okcheck1040) (range_result _ 1060 20 okcheck1060)) (KnechtGeometry.joinCoverage (range_result _ 1080 20 okcheck1080) (KnechtGeometry.joinCoverage (range_result _ 1100 20 okcheck1100) (range_result _ 1120 20 okcheck1120)))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 1140 20 okcheck1140) (KnechtGeometry.joinCoverage (range_result _ 1160 20 okcheck1160) (range_result _ 1180 20 okcheck1180))) (KnechtGeometry.joinCoverage (range_result _ 1200 20 okcheck1200) (KnechtGeometry.joinCoverage (range_result _ 1220 20 okcheck1220) (range_result _ 1240 20 okcheck1240)))))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 1260 20 okcheck1260) (range_result _ 1280 20 okcheck1280)) (KnechtGeometry.joinCoverage (range_result _ 1300 20 okcheck1300) (KnechtGeometry.joinCoverage (range_result _ 1320 20 okcheck1320) (range_result _ 1340 20 okcheck1340)))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 1360 20 okcheck1360) (KnechtGeometry.joinCoverage (range_result _ 1380 20 okcheck1380) (range_result _ 1400 20 okcheck1400))) (KnechtGeometry.joinCoverage (range_result _ 1420 20 okcheck1420) (KnechtGeometry.joinCoverage (range_result _ 1440 20 okcheck1440) (range_result _ 1460 20 okcheck1460))))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 1480 20 okcheck1480) (range_result _ 1500 20 okcheck1500)) (KnechtGeometry.joinCoverage (range_result _ 1520 20 okcheck1520) (KnechtGeometry.joinCoverage (range_result _ 1540 20 okcheck1540) (range_result _ 1560 20 okcheck1560)))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 1580 20 okcheck1580) (KnechtGeometry.joinCoverage (range_result _ 1600 20 okcheck1600) (range_result _ 1620 20 okcheck1620))) (KnechtGeometry.joinCoverage (range_result _ 1640 20 okcheck1640) (KnechtGeometry.joinCoverage (range_result _ 1660 20 okcheck1660) (range_result _ 1680 2 okcheck1680)))))))) i (by omega) hin
theorem allrowOK (i: ℕ) (hin : i < 96) : rowOK i = true := (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 0 4 rowOKcheck0) (KnechtGeometry.joinCoverage (range_result _ 4 4 rowOKcheck4) (range_result _ 8 4 rowOKcheck8))) (KnechtGeometry.joinCoverage (range_result _ 12 4 rowOKcheck12) (KnechtGeometry.joinCoverage (range_result _ 16 4 rowOKcheck16) (range_result _ 20 4 rowOKcheck20)))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 24 4 rowOKcheck24) (KnechtGeometry.joinCoverage (range_result _ 28 4 rowOKcheck28) (range_result _ 32 4 rowOKcheck32))) (KnechtGeometry.joinCoverage (range_result _ 36 4 rowOKcheck36) (KnechtGeometry.joinCoverage (range_result _ 40 4 rowOKcheck40) (range_result _ 44 4 rowOKcheck44))))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 48 4 rowOKcheck48) (KnechtGeometry.joinCoverage (range_result _ 52 4 rowOKcheck52) (range_result _ 56 4 rowOKcheck56))) (KnechtGeometry.joinCoverage (range_result _ 60 4 rowOKcheck60) (KnechtGeometry.joinCoverage (range_result _ 64 4 rowOKcheck64) (range_result _ 68 4 rowOKcheck68)))) (KnechtGeometry.joinCoverage (KnechtGeometry.joinCoverage (range_result _ 72 4 rowOKcheck72) (KnechtGeometry.joinCoverage (range_result _ 76 4 rowOKcheck76) (range_result _ 80 4 rowOKcheck80))) (KnechtGeometry.joinCoverage (range_result _ 84 4 rowOKcheck84) (KnechtGeometry.joinCoverage (range_result _ 88 4 rowOKcheck88) (range_result _ 92 4 rowOKcheck92)))))) i (by omega) hin
theorem valid : ValidRows 96 stock lookup := by
  intro i hi
  have hx : (lookup i).Nodup ∧ _ := of_decide_eq_true (allrowOK i hi)
  refine ⟨hx.1,fun t => ?_⟩
  have e := congrArg (fun S : Finset ℕ => t∈S) hx.2
  simpa only [List.mem_toFinset,List.mem_filter,stock] using (Iff.of_eq e)

set_option maxRecDepth 5000 in
theorem certified (i : ℕ) (hi : i < cert.size) : value i = maskCount stock (board i) :=
  stream_value (by decide +kernel) valid cert allok i hi
end Knechttrim

namespace Knechttrim
open KnechtGeometry KnechtSphinx SphinxSeed ShortSphinx
def jOff (i : ℕ) := let j:=i/64; let q:ℕ:=(if j<1 then 0x4f0a35512b057cb3170aef608c6593b35686d45afb6d6f6e41cf3b3782f59f5c0081d0721543888d16e34c7e91928657cbd99736673cfca1546293534a9355eb2d73b0365ad25b2b81756f55f8c1b88b1863eca79873b684 else 0x6d8f01fc4308d12827a52cac9672ea60ccc1a6368724ef1ec40283d0ea2b47291d2aa6a); (q >>> (11*(i%64))) &&& 0x7ff
def iRank (i : ℕ) := let j:=i/64; let q:ℕ:=(if j<2 then (if j<1 then 0xc0400c0201003008030080200c0200802008020040100801004010040000401000000040000000 else 0x2006018080180601c05018070140501c04014070100401c0401006010030180400c050100301003) else (if j<3 then 0x280a02c0a0240b028090280a0200a02408028090200902008024070200901c07024070180901c06 else (if j<4 then 0x480c030110300c0400c0300f0300c0380c0300d0300c0300c0300c02c0c02c0b02c0b02c0b0280b else 0xd0540e034140380d0500d034140300c0500c030130300c))); (q >>> (5*(i%64))) &&& 0x1f
def classArea (v : CellPair) := 64+((support (lMask v.1)).card+(16-(support (rMask v.2)).card))
def pointr (v : CellPair) := jOff v.2.val + iRank (v.1.val*6+((support (rMask v.2)).card+4)%6)
def pairTest (v : CellPair) := if 6 ∣ classArea v then
    decide (pointr v < cert.size ∧ board (pointr v) = rawBoard v ∧ value (pointr v) = ShortSphinx.W v.1 v.2)
  else decide (ShortSphinx.W v.1 v.2 = 0)
def pairOf (k : ℕ) : CellPair := (⟨k/90%49,Nat.mod_lt _ (by decide)⟩,⟨k%90,Nat.mod_lt _ (by decide)⟩)
def checkPair (k : ℕ) := pairTest (pairOf k)
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow0 : verifyRange checkPair 0 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow90 : verifyRange checkPair 90 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow180 : verifyRange checkPair 180 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow270 : verifyRange checkPair 270 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow360 : verifyRange checkPair 360 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow450 : verifyRange checkPair 450 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow540 : verifyRange checkPair 540 90 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow630 : verifyRange checkPair 630 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow720 : verifyRange checkPair 720 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow810 : verifyRange checkPair 810 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow900 : verifyRange checkPair 900 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow990 : verifyRange checkPair 990 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow1080 : verifyRange checkPair 1080 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow1170 : verifyRange checkPair 1170 90 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow1260 : verifyRange checkPair 1260 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow1350 : verifyRange checkPair 1350 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow1440 : verifyRange checkPair 1440 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow1530 : verifyRange checkPair 1530 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow1620 : verifyRange checkPair 1620 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow1710 : verifyRange checkPair 1710 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow1800 : verifyRange checkPair 1800 90 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow1890 : verifyRange checkPair 1890 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow1980 : verifyRange checkPair 1980 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow2070 : verifyRange checkPair 2070 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow2160 : verifyRange checkPair 2160 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow2250 : verifyRange checkPair 2250 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow2340 : verifyRange checkPair 2340 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow2430 : verifyRange checkPair 2430 90 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow2520 : verifyRange checkPair 2520 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow2610 : verifyRange checkPair 2610 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow2700 : verifyRange checkPair 2700 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow2790 : verifyRange checkPair 2790 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow2880 : verifyRange checkPair 2880 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow2970 : verifyRange checkPair 2970 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow3060 : verifyRange checkPair 3060 90 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow3150 : verifyRange checkPair 3150 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow3240 : verifyRange checkPair 3240 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow3330 : verifyRange checkPair 3330 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow3420 : verifyRange checkPair 3420 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow3510 : verifyRange checkPair 3510 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow3600 : verifyRange checkPair 3600 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow3690 : verifyRange checkPair 3690 90 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow3780 : verifyRange checkPair 3780 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow3870 : verifyRange checkPair 3870 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow3960 : verifyRange checkPair 3960 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow4050 : verifyRange checkPair 4050 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow4140 : verifyRange checkPair 4140 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow4230 : verifyRange checkPair 4230 90 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checkRow4320 : verifyRange checkPair 4320 90 = true := by decide +kernel
end Knechttrim

namespace Knechttrim
open KnechtGeometry KnechtSphinx SphinxSeed ShortSphinx Finset
theorem tested (i : ℕ) (h : i<4410) : checkPair i=true := (joinCoverage (joinCoverage (joinCoverage (joinCoverage (joinCoverage (range_result _ 0 90 checkRow0) (joinCoverage (range_result _ 90 90 checkRow90) (range_result _ 180 90 checkRow180))) (joinCoverage (range_result _ 270 90 checkRow270) (joinCoverage (range_result _ 360 90 checkRow360) (range_result _ 450 90 checkRow450)))) (joinCoverage (joinCoverage (range_result _ 540 90 checkRow540) (joinCoverage (range_result _ 630 90 checkRow630) (range_result _ 720 90 checkRow720))) (joinCoverage (range_result _ 810 90 checkRow810) (joinCoverage (range_result _ 900 90 checkRow900) (range_result _ 990 90 checkRow990))))) (joinCoverage (joinCoverage (joinCoverage (range_result _ 1080 90 checkRow1080) (joinCoverage (range_result _ 1170 90 checkRow1170) (range_result _ 1260 90 checkRow1260))) (joinCoverage (range_result _ 1350 90 checkRow1350) (joinCoverage (range_result _ 1440 90 checkRow1440) (range_result _ 1530 90 checkRow1530)))) (joinCoverage (joinCoverage (range_result _ 1620 90 checkRow1620) (joinCoverage (range_result _ 1710 90 checkRow1710) (range_result _ 1800 90 checkRow1800))) (joinCoverage (range_result _ 1890 90 checkRow1890) (joinCoverage (range_result _ 1980 90 checkRow1980) (range_result _ 2070 90 checkRow2070)))))) (joinCoverage (joinCoverage (joinCoverage (joinCoverage (range_result _ 2160 90 checkRow2160) (joinCoverage (range_result _ 2250 90 checkRow2250) (range_result _ 2340 90 checkRow2340))) (joinCoverage (range_result _ 2430 90 checkRow2430) (joinCoverage (range_result _ 2520 90 checkRow2520) (range_result _ 2610 90 checkRow2610)))) (joinCoverage (joinCoverage (range_result _ 2700 90 checkRow2700) (joinCoverage (range_result _ 2790 90 checkRow2790) (range_result _ 2880 90 checkRow2880))) (joinCoverage (range_result _ 2970 90 checkRow2970) (joinCoverage (range_result _ 3060 90 checkRow3060) (range_result _ 3150 90 checkRow3150))))) (joinCoverage (joinCoverage (joinCoverage (range_result _ 3240 90 checkRow3240) (joinCoverage (range_result _ 3330 90 checkRow3330) (range_result _ 3420 90 checkRow3420))) (joinCoverage (range_result _ 3510 90 checkRow3510) (joinCoverage (range_result _ 3600 90 checkRow3600) (range_result _ 3690 90 checkRow3690)))) (joinCoverage (joinCoverage (range_result _ 3780 90 checkRow3780) (joinCoverage (range_result _ 3870 90 checkRow3870) (range_result _ 3960 90 checkRow3960))) (joinCoverage (joinCoverage (range_result _ 4050 90 checkRow4050) (range_result _ 4140 90 checkRow4140)) (joinCoverage (range_result _ 4230 90 checkRow4230) (range_result _ 4320 90 checkRow4320))))))) i (by omega) h

private theorem testedAt (v : CellPair) : pairTest v = true := by
  let k:=v.1.val*90+v.2.val
  have b1:=v.1.isLt
  have b2:=v.2.isLt
  have eq : pairOf k=v := Prod.ext (Fin.ext (by dsimp [pairOf,k]; omega)) (Fin.ext (by dsimp [pairOf,k]; omega))
  have h := tested k (by dsimp [k]; omega)
  change pairTest (pairOf k) =true at h
  rwa [eq] at h

variable [refWidth : KnechtGeometry.FrameReference]

theorem corner_weight (v : CellPair) : (chamber (labelAt v).1.val (labelAt v).2.val).card = ShortSphinx.W v.1 v.2 := by
  rw [chamber_concrete _ grid_stock,concrete_raw]
  have ht := testedAt v
  by_cases ar : 6 ∣ classArea v
  · rw [pairTest,if_pos ar,decide_eq_true_eq] at ht
    obtain ⟨bound,b,e⟩ := ht
    rw [←b,←e]
    exact (certified _ bound).symm
  · rw [pairTest,if_neg ar,decide_eq_true_eq] at ht
    rw [ht]
    by_contra nonzero
    apply ar
    change 6 ∣ 64 + _
    rw [←board_card v]
    exact six_area nonzero
end Knechttrim

namespace KnechtGeometry
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset ShortSphinx

private theorem starts_eq : starts = List.ofFn lMask := by decide +kernel
private theorem finishes_eq : finishes = List.ofFn rMask := by decide +kernel

private theorem targetLabel (p : PortPair) (a : encode p.1.val∈starts)
    (b : encode p.2.val∈finishes) : ∃ j, labelAt j=p := by
  rw [starts_eq,List.mem_ofFn] at a
  rw [finishes_eq,List.mem_ofFn] at b
  obtain ⟨i,h⟩ := a
  obtain ⟨j,e⟩ := b
  refine ⟨(i,j),Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change support (lMask i)=_
    rw [h,support_encode]
  · change support (rMask j)=_
    rw [e,support_encode]

variable [refWidth : KnechtGeometry.FrameReference]

private noncomputable def summand (k : ℕ) (p : Profile) :=
  (∏ i, (chamber (p i).1.val (p i).2.val).card) * ∏ i, links k p i

private theorem head_label {A B : Finset ℕ} (a : A⊆range 16) (b : B⊆range 16)
    (h : (chamber A B).Nonempty) : ∃ s : State,mask s=encode A := by
  have E := pair_equiv A B a b
  generalize chamber A B=U at E h
  obtain ⟨f,hf⟩ := h
  let c := E.symm ⟨f,hf⟩
  obtain ⟨s,hs⟩ := in_state c.val
  exact ⟨s,hs.trans (congrArg encode c.property.2.1)⟩

private theorem pull_sum {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X→Y) (hf : Function.Injective f)
    (g : Y→ℕ) (surj : ∀ y, g y≠0 → ∃ x, f x=y) :
    ∑ y,g y=∑ x,g (f x) := by
  rw [←sum_image hf.injOn]
  symm
  apply sum_subset (subset_univ _)
  intro y _ hy
  by_contra nz
  obtain ⟨v,hv⟩ := surj y nz
  exact hy (mem_image.mpr ⟨v,mem_univ v,hv⟩)

set_option maxRecDepth 5000 in
private theorem supported {k : ℕ} (hk : 3≤k) (p : Profile) (h : summand k p≠0) :
    ∃ f, assign f=p := by
  have fac := mul_ne_zero_iff.mp h
  have chambers := Finset.prod_ne_zero_iff.mp fac.1
  have ar := Finset.prod_ne_zero_iff.mp fac.2
  have conn (i : Fin 3) : encode (p i).1.val∈starts ∧ encode (p (next i)).2.val∈finishes := by
    have ch : (chamber (p i).1.val (p i).2.val).Nonempty :=
      card_pos.mp (Nat.pos_of_ne_zero (chambers i (mem_univ i)))
    obtain ⟨s,src⟩ := head_label (mem_powerset.mp (p i).1.property) (mem_powerset.mp (p i).2.property) ch
    have hx := card_pos.mp (Nat.pos_of_ne_zero (ar i (mem_univ _)))
    change (routes k (encode (p i).1.val) (encode (p (next i)).2.val)).Nonempty at hx
    rw [←src] at hx ⊢
    exact live_if_path hk hx
  have lane (i : Fin 3) := (conn (prev i)).2
  have hn (i : Fin 3) : next (prev i)=i := by fin_cases i <;> rfl
  choose f hf using fun i => targetLabel (p i) (conn i).1 ((hn i) ▸ (lane i))
  exact ⟨f,funext hf⟩

private theorem route_cast (k : ℕ) (p : Fin 3→CellPair) (i : Fin 3) :
    (links k (assign p) i : ℤ) = walk k (L (p i).1) (R (p (nxt i)).2) := by
  change ((routes k (encode (support (lMask (p i).1))) (encode (support (rMask (p (nxt i)).2)))).card : ℤ)=_
  rw [encode_support',encode_support']
  exact (route_walk ..).trans (physical_agrees ..)

set_option maxRecDepth 5000 in
theorem source_equal (n : ℕ) (hn : 7≤n) (weight : ∀ v : CellPair,
    (chamber (labelAt v).1.val (labelAt v).2.val).card=ShortSphinx.W v.1 v.2) : (a n : ℤ)=tr (n-4) := by
  classical
  let k:=n-4
  have src : a n=∑ p : Profile, summand k p := by
    rw [profile_trace n (by omega)]
    apply sum_congr rfl
    intro p _
    simp only [summand,Fin.prod_univ_three,mul_assoc,k]
  have red : ∑ p : Profile, summand k p=∑ v : Fin 3→CellPair, summand k (assign v) := by
    exact pull_sum assign assign_inj (summand k) (supported (by dsimp [k]; omega))
  rw [src,red,Nat.cast_sum]
  apply sum_congr rfl
  intro p _
  simp only [summand,Nat.cast_mul,Nat.cast_prod,route_cast,assign,weight,k]

end KnechtGeometry

namespace KnechtGeometry
variable [refWidth : FrameReference]
open ShortSphinx OMA.S_oeis_a366704
omit refWidth in
theorem sparse_trace (n : ℕ) (hn : 7≤n) : (a n : ℤ)=ShortSphinx.tr (n-4) := by
  letI : FrameReference := ⟨20,by decide⟩
  exact source_equal n hn Knechttrim.corner_weight
end KnechtGeometry



namespace ShortSphinx
open KnechtSphinx
def support0 : Array ℕ := #[0x1000000001, 0x2, 0x40020400a80000000404, 0x18002000000000040000048, 0x100, 0x200, 0x2000, 0x800, 0x2000, 0x21004000, 0x8000, 0x10000000000400030000, 0x2000, 0x80000, 0x4800020, 0x21004000, 0x4000000000082000090, 0x100000000, 0x200000000, 0x10000000000400030000, 0x800000000, 0x1000000001, 0x2000000000, 0x4000000000, 0x4000000000080000090, 0x40020400a80000000404, 0x8004081f400018643020, 0x108000, 0x820812240110000000000, 0x401020008000000000, 0x820812240110000000000, 0x5004080020080108090, 0x820812240110000000000, 0x20048028500240000000000, 0x820812240110000000000, 0x300180000000000000000, 0x400200000000000000000, 0x820812240110000000000, 0x820812240110000000000, 0x18000000000000000000000, 0x820812240110000000000, 0x820812240110000000000, 0x18000000000000000000000, 0x820812240110000000000, 0x1000000000000000000000, 0x2000000000000000000000, 0x4080040800400000000000, 0x18000000000000000000000, 0x20048028500240000000000]
def constant0 : Array ℕ := #[0x0, 0x2, 0x0, 0x0, 0x0, 0x200, 0x2000, 0x0, 0x2000, 0x0, 0x0, 0x0, 0x2000, 0x80000, 0x20, 0x0, 0x0, 0x0, 0x200000000, 0x0, 0x800000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x5000000040020, 0x0, 0x0, 0x0, 0x0, 0x20000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8000000000000000000000, 0x0]
def support1 : Array ℕ := #[0x20048028500240000000000, 0x4080040800400000000000, 0x820812240110000000000, 0x8004081f400018643020, 0x4000000000, 0x800000000, 0x8000, 0x100000000, 0x8000, 0x1000000001, 0x18000000000000000000000, 0x40020400a80000000404, 0x8000, 0x4800020, 0x1000000000000000000000, 0x1000000001, 0x2, 0x2000000000000000000000, 0x2000000000, 0x40020400a80000000404, 0x400200000000000000000, 0x20048028500240000000000, 0x401020008000000000, 0x300180000000000000000, 0x0, 0x820812240110000000000, 0x5004080020080108090, 0x18000000000000000000000, 0x10000000000400030000, 0x200000000, 0x10000000000400030000, 0x18002000000000040000048, 0x10000000000400030000, 0x21004000, 0x10000000000400030000, 0x100, 0x200, 0x10000000000400030000, 0x10000000000400030000, 0x2000, 0x10000000000400030000, 0x10000000000400030000, 0x2000, 0x10000000000400030000, 0x80000, 0x800, 0x4000000000082000090, 0x2000, 0x21004000]
def constant1 : Array ℕ := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x800000000, 0x0, 0x0, 0x0, 0x0, 0x8000000000000000000000, 0x0, 0x0, 0x800020, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x200000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x20000000000, 0x0, 0x0, 0x0, 0x0, 0x40, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x80000, 0x0, 0x0, 0x2000, 0x0]
def tag (b : Bool) (l : Fin 49) (r : Fin 90) : ℕ :=
  if !((if b then support1 else support0)[l.val]?.getD 0).testBit r.val then 0
  else if ((if b then constant1 else constant0)[l.val]?.getD 0).testBit r.val then 1
  else if !b && l == 26 && r == 13 then 2 else 3
def formula (c : ℕ) (j : ℕ) : ℤ := if c=0 then 0 else if c=1 then 1 else 2*(j:ℤ)+1
def baseLen (b : Bool) : ℕ := if b then 4 else 3
end ShortSphinx

namespace ShortSphinx
open KnechtSphinx

def pathsList : ℕ → State → List State
  | 0,s => [s]
  | n+1,s => (neighbors s).flatMap (pathsList n)
theorem walk_eval (n : ℕ) (s t : State) :
    walk n s t = ((pathsList n s).count t : ℤ) := by
  induction n generalizing s with
  | zero =>
    by_cases e : s=t
    · subst t; simp [walk,pathsList]
    · simp [walk,pathsList,e]
  | succ n ih =>
    rw [walk,Function.iterate_succ_apply']
    change (((neighbors s).map (fun u => walk n u t)).sum) = _
    simp only [ih,pathsList]
    have aux (l : List State) : ((l.map fun u => ((pathsList n u).count t : ℤ)).sum) =
        (((l.flatMap (pathsList n)).count t : ℕ):ℤ) := by
      induction l with
      | nil => simp
      | cons a as ih' => simp [ih',List.count_append]
    exact aux _

def checkRow (b : Bool) (i : Fin 49) : Bool :=
  (List.finRange 5).all fun j =>
    let ends := pathsList (baseLen b+3*j.val) (L i)
    (List.finRange 90).all fun r =>
      let c := tag b i r
      c==3 || ((ends.count (R r) : ℤ) == formula c j.val)

end ShortSphinx

namespace ShortSphinx
private def port (q r : Fin 7) : Fin 49 := ⟨7*q.val+r.val,by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem batch0 : ∀ b : Bool, ∀ r : Fin 7, checkRow b (port 0 r) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem batch1 : ∀ b : Bool, ∀ r : Fin 7, checkRow b (port 1 r) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem batch2 : ∀ b : Bool, ∀ r : Fin 7, checkRow b (port 2 r) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem batch3 : ∀ b : Bool, ∀ r : Fin 7, checkRow b (port 3 r) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem batch4 : ∀ b : Bool, ∀ r : Fin 7, checkRow b (port 4 r) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem batch5 : ∀ b : Bool, ∀ r : Fin 7, checkRow b (port 5 r) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem batch6 : ∀ b : Bool, ∀ r : Fin 7, checkRow b (port 6 r) = true := by decide +kernel
private theorem batches (b : Bool) (q r : Fin 7) : checkRow b (port q r) = true := by
  fin_cases q
  · exact batch0 b r
  · exact batch1 b r
  · exact batch2 b r
  · exact batch3 b r
  · exact batch4 b r
  · exact batch5 b r
  · exact batch6 b r
theorem matrix_checked (b : Bool) (i : Fin 49) : checkRow b i = true := by
  let q : Fin 7 := ⟨i.val/7, by omega⟩
  let r : Fin 7 := ⟨i.val%7, by omega⟩
  have h : port q r = i := by apply Fin.ext; dsimp [port,q,r]; omega
  rw [←h]
  exact batches b q r
end ShortSphinx

namespace ShortSphinx
open KnechtSphinx

theorem short_eq {f g : ℕ → ℤ} (hf : Short f) (hg : Short g)
    (seed : ∀ j < 4, f j=g j) (j : ℕ) : f j=g j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j<4
    · exact seed _ small
    let n := j-4
    have eq : j=n+4 := by dsimp [n]; omega
    have F := hf n
    have G := hg n
    rw [ih (n+1) (by omega), ih (n+2) (by omega), ih (n+3) (by omega), ih n (by omega)] at F
    rw [eq]
    omega

theorem formula_walk (checked : ∀ b i, checkRow b i=true) (b : Bool)
    (i : Fin 49) (r : Fin 90) (hc : tag b i r ≠ 3) (j : ℕ) :
    walk (baseLen b+3*j) (L i) (R r) = formula (tag b i r) j := by
  let c := tag b i r
  have hs (d : Fin 5) : walk (baseLen b+3*d.val) (L i) (R r) = formula c d.val := by
    have X := List.all_eq_true.mp (checked b i) d (List.mem_finRange d)
    have Y := List.all_eq_true.mp X r (List.mem_finRange r)
    simp [hc,←walk_eval,c] at Y ⊢
    exact Y
  cases j with
  | zero => exact hs 0
  | succ k =>
    let B := baseLen b+3
    have large : 6 ≤ B := by cases b <;> decide
    have f := walk_short (L i) (R r) B large
    have g : Short (fun u => formula c (u+1)) := by
      intro u
      simp only [formula]
      split
      · ring
      · split
        · ring
        · push_cast
          ring
    have eq := short_eq f g (by
      intro d hd
      have e := hs ⟨d+1,by omega⟩
      simpa [B, Nat.mul_add, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using e) k
    simpa [B,Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using eq
end ShortSphinx

namespace ShortSphinx
open Finset KnechtSphinx
abbrev Vtx := Fin 49 × Fin 90
abbrev Triple := Fin 3 → Vtx
def corners : Finset Vtx := (weights.map Prod.fst).toFinset
def successors (b : Bool) (v : Vtx) : Finset Vtx := corners.filter (fun w => tag b v.1 w.2 ≠ 0)
def cycles (b : Bool) : Finset Triple := corners.biUnion fun x => (successors b x).biUnion fun y =>
  ((successors b y).filter (fun z => tag b z.1 x.2 ≠ 0)).image fun z => ![x,y,z]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem corner_pos {x : Vtx} (h : W x.1 x.2 ≠ 0) : x ∈ corners := by
  by_contra e
  have absent : weights.lookup x = none := by
    apply List.lookup_eq_none_iff.mpr
    intro z hz
    apply bne_iff_ne.mpr
    intro he
    exact e (List.mem_toFinset.mpr (he ▸ List.mem_map_of_mem hz))
  simp [W,absent] at h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem mem_cycles {b : Bool} (p : Triple) (h : ∀ i, p i∈corners)
    (e : ∀ i, tag b (p i).1 (p (nxt i)).2 ≠ 0) : p ∈ cycles b := by
  refine mem_biUnion.mpr ⟨p 0,h _,mem_biUnion.mpr ⟨p 1,mem_filter.mpr ⟨h _,e 0⟩,?_⟩⟩
  refine mem_image.mpr ⟨p 2, mem_filter.mpr ⟨mem_filter.mpr ⟨h _,e 1⟩,e 2⟩,?_⟩
  funext i
  fin_cases i <;> rfl

def weight (p : Triple) : ℕ := ∏ i, W (p i).1 (p i).2
def kind (b : Bool) (p : Triple) (i : Fin 3) := tag b (p i).1 (p (nxt i)).2
def special (b : Bool) (p : Triple) : Bool := (List.finRange 3).any fun i => kind b p i == 2
def acceptable (b : Bool) (p : Triple) : Bool :=
  ((List.finRange 3).all fun i => (kind b p i == 1 || kind b p i == 2)) &&
  ((List.finRange 3).countP (fun i => kind b p i == 2) ≤ 1)
end ShortSphinx

namespace ShortSphinx
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem compact_values (b : Bool) :
    ((cycles b).filter (fun p => acceptable b p=false)).card = 0 ∧
    (∑ p ∈ cycles b, weight p) = (if b then 144 else 576) ∧
    (∑ p ∈ cycles b, (if special b p then weight p else 0)) = (if b then 0 else 90) := by
  cases b <;> decide +kernel
set_option maxRecDepth 8000 in
theorem cycle_values (b : Bool) :
    (∀ p ∈ cycles b, acceptable b p=true) ∧
    (∑ p ∈ cycles b, weight p) = (if b then 144 else 576) ∧
    (∑ p ∈ cycles b, (if special b p then weight p else 0)) = (if b then 0 else 90) := by
  obtain ⟨empty, stats⟩ := compact_values b
  refine ⟨?_,stats⟩
  intro p hp
  cases h : acceptable b p with
  | true => rfl
  | false =>
    have bad : p ∈ (cycles b).filter (fun q => acceptable b q=false) := Finset.mem_filter.mpr (And.intro hp h)
    rw [Finset.card_eq_zero.mp empty] at bad
    exact False.elim (Finset.notMem_empty _ bad)
end ShortSphinx

namespace ShortSphinx
open Finset KnechtSphinx

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem reduce_trace (checked : ∀ b i, checkRow b i=true) (b : Bool) (j : ℕ) :
    tr (baseLen b+3*j) =
     ∑ p ∈ cycles b, (∏ i, (W (p i).1 (p i).2:ℤ)) *
       ∏ i, walk (baseLen b+3*j) (L (p i).1) (R (p (nxt i)).2) := by
  classical
  apply (sum_subset (subset_univ _) ?_).symm
  intro p _ hp
  by_contra nz
  apply hp
  refine mem_cycles (b := b) p ?_ ?_
  · intro i
    apply corner_pos (x := p i)
    intro hz
    have e : ∏ i, (W (p i).1 (p i).2 : ℤ) = 0 :=
      prod_eq_zero (mem_univ i) (by exact_mod_cast hz)
    simp [e] at nz
  · intro i hz
    have h := formula_walk checked b (p i).1 (p (nxt i)).2 (by omega) j
    rw [hz] at h
    have e : (∏ i, walk (baseLen b+3*j) (L (p i).1) (R (p (nxt i)).2))=0 :=
      prod_eq_zero (mem_univ i) (by simpa [formula] using h)
    simp [e] at nz

private theorem three_model (a c d : ℕ) (x : ℕ) (h :
    (([a,c,d].all (fun v => v==1 || v==2)) &&
      ([a,c,d].countP (· == 2) ≤ 1)) = true) :
    formula a x*formula c x*formula d x =
      1 + if ([a,c,d].any (· == 2)) then 2*(x:ℤ) else 0 := by
  have ha : a=1 ∨ a=2 := by simpa using ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1) a (by simp))
  have hc : c=1 ∨ c=2 := by simpa using ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1) c (by simp))
  have hd : d=1 ∨ d=2 := by simpa using ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1) d (by simp))
  rcases ha with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    simp_all [formula] <;> ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem from_vals (checked : ∀ b i, checkRow b i=true) (b : Bool) (j : ℕ)
    (cert : (∀ p ∈ cycles b, acceptable b p=true) ∧
    (∑ p ∈ cycles b, weight p) = (if b then 144 else 576) ∧
    (∑ p ∈ cycles b, (if special b p then weight p else 0)) = (if b then 0 else 90)) :
    tr (baseLen b+3*j) = (if b then 144 else 576+180*(j:ℤ)) := by
  rw [reduce_trace checked]
  have eq (p : Triple) (hp : p∈cycles b) :
      (∏ i, (W (p i).1 (p i).2:ℤ)) *
       (∏ i, walk (baseLen b+3*j) (L (p i).1) (R (p (nxt i)).2)) =
       (weight p:ℤ) + 2*(j:ℤ)*(if special b p then (weight p:ℤ) else 0) := by
    have ok : acceptable b p = true := cert.1 p hp
    have alltag (i : Fin 3) : kind b p i ≠ 3 := by
      have h := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1) i (List.mem_finRange i)
      simp at h
      omega
    rw [show (∏ i, (W (p i).1 (p i).2:ℤ))=(weight p:ℤ) by simp [weight]]
    have ff := fun i => formula_walk checked b (p i).1 (p (nxt i)).2 (alltag i) j
    simp_rw [ff]
    rw [Fin.prod_univ_three]
    have v := three_model (kind b p 0) (kind b p 1) (kind b p 2) j (by exact ok)
    change (weight p:ℤ)*(formula (kind b p 0) j*formula (kind b p 1) j*formula (kind b p 2) j) = _
    rw [v]
    change (weight p:ℤ)*(1+ if special b p then 2*(j:ℤ) else 0) = _
    split <;> ring
  rw [sum_congr rfl eq,Finset.sum_add_distrib,←Finset.mul_sum]
  have a := congrArg (fun x : ℕ => (x:ℤ)) cert.2.1
  have c := congrArg (fun x : ℕ => (x:ℤ)) cert.2.2
  cases b <;> push_cast at a c <;> simp at a c ⊢ <;> rw [a,c] <;> ring
end ShortSphinx


namespace ShortSphinx
theorem all_counts (k : ℕ) (hk : 2 ≤ k) :
    tr (3*k+1-4) = ((180*k+216:ℕ):ℤ) ∧ tr (3*k+2-4) = 144 := by
  let j := k-2
  have a := from_vals matrix_checked false j (cycle_values false)
  have b := from_vals matrix_checked true j (cycle_values true)
  simp only [baseLen, Bool.false_eq_true, if_false, if_true] at a b
  have u : 3*k+1-4 = 3+3*j := by dsimp [j]; omega
  have v : 3*k+2-4 = 4+3*j := by dsimp [j]; omega
  rw [u,v,a,b]
  constructor
  · have h : k=j+2 := by dsimp [j]; omega
    rw [h]
    push_cast
    ring
  · rfl
end ShortSphinx


open OMA.S_oeis_a366704 in
theorem OMA.solution : type_of% @OMA.S_oeis_a366704.main := by
  constructor
  · intro k
    rcases k with _|k
    · exact KnechtHalf2.count
    rcases k with _|k
    · exact KnechtHalf5.count
    have h := (KnechtGeometry.sparse_trace (3*(k+2)+2) (by omega)).trans
      (ShortSphinx.all_counts (k+2) (by omega)).2
    exact_mod_cast h
  · intro k
    rcases k with _|k
    · exact KnechtHalf1.count
    rcases k with _|k
    · exact KnechtHalf4.count
    have h := (KnechtGeometry.sparse_trace (3*(k+2)+1) (by omega)).trans
      (ShortSphinx.all_counts (k+2) (by omega)).1
    exact_mod_cast h
