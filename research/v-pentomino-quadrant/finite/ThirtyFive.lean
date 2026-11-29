import OMAStatements.S_oeis_a214294

/-!
# A 242-tile packing on the 35-square

A literal packing by V-pentominoes gives the registered OEIS A214294 a(35) ≥ 242.
Each encoded tile is decoded into its physical cells, checked against the board,
and tested for mutual disjointness. This file establishes the lower bound.
Source: https://oeis.org/A214294 .
-/

namespace VBoard
open OMA.S_oeis_a214294

theorem tile_size (i j a b : ℕ) (ha : a≤1) (hb : b≤1) :
    (vCells i j a b).card = 5 := by
  let f : ℕ×ℕ → ℕ×ℕ := fun p => (i+p.1,j+p.2)
  have h : vCells i j a b = (vCells 0 0 a b).image f := by
    simp [vCells, f, Finset.image_union, Finset.image_image, Function.comp_def]
  have hf : Function.Injective f := by
    rintro ⟨u,v⟩ ⟨w,z⟩ h
    simpa [f] using h
  rw [h,Finset.card_image_of_injective _ hf]
  interval_cases a <;> interval_cases b <;> decide

theorem covered_subset (n : ℕ) {F : Finset (Finset (ℕ×ℕ))} (hp : IsPacking n F) :
    F.biUnion id ⊆ (Finset.range n).product (Finset.range n) := by
  intro p hm
  obtain ⟨s,hs,hm⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := hp.1 s hs
  change p ∈ vCells i j a b at hm
  simp only [vCells,Finset.mem_union,Finset.mem_image,Finset.mem_range] at hm
  rcases hm with ⟨k,hk,rfl⟩|⟨k,hk,rfl⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩

theorem area_identity (n : ℕ) {F : Finset (Finset (ℕ×ℕ))} (hp : IsPacking n F) :
    (((Finset.range n).product (Finset.range n)) \ F.biUnion id).card + 5*F.card=n^2 := by
  have ht : ∀ s ∈ F, s.card=5 := by
    intro s hs
    obtain ⟨i,j,a,b,_,_,ha,hb,rfl⟩ := hp.1 s hs
    exact tile_size i j a b ha hb
  have cov : (F.biUnion id).card = 5*F.card := by
    rw [Finset.card_biUnion hp.2]
    calc
      ∑ s ∈ F, (id s).card = ∑ _ ∈ F, 5 := Finset.sum_congr rfl ht
      _ = 5*F.card := by simp [Nat.mul_comm]
  have h := Finset.card_sdiff_add_card_eq_card (covered_subset n hp)
  simpa [cov,pow_two] using h

theorem bounded (n : ℕ) : BddAbove {k : ℕ | ∃ F, IsPacking n F ∧ F.card=k} := by
  refine ⟨n^2,?_⟩
  rintro k ⟨F,hp,rfl⟩
  have := area_identity n hp
  omega

theorem maximum_witness (n : ℕ) : ∃ F, IsPacking n F ∧ F.card=a n := by
  apply Nat.sSup_mem (s:={k : ℕ | ∃ F, IsPacking n F ∧ F.card=k})
  · exact ⟨0,∅,by simp [IsPacking],rfl⟩
  · exact bounded n

end VBoard

namespace VExamples
open OMA.S_oeis_a214294 Finset

private def cells (i j a b : ℕ) : List (ℕ × ℕ) :=
  [(i+2*a,j),(i+2*a,j+1),(i+2*a,j+2),(i+1,j+2*b),(i+2*(1-a),j+2*b)]

private theorem physical (i j a b : ℕ) (ha : a≤1) (hb : b≤1) :
    (cells i j a b).toFinset = vCells i j a b := by
  have r : range 3 = {0,1,2} := by decide
  interval_cases a <;> interval_cases b <;>
    (ext p; simp [cells, vCells, r]; tauto)

private def tile (n k : ℕ) := vCells (k/4/n) (k/4%n) (k/2%2) (k%2)

private def indices (n k : ℕ) : List ℕ :=
  (cells (k/4/n) (k/4%n) (k/2%2) (k%2)).map fun p => n*p.1+p.2

private def fits (n k : ℕ) : Bool := decide (k/4/n+3 ≤ n ∧ k/4%n+3 ≤ n)

private def unused : List ℕ → ℕ → Bool
  | [], _ => true
  | i :: rest, seen => !seen.testBit i && unused rest (seen ||| 2^i)

private theorem unused_sound {l : List ℕ} {seen : ℕ} (h : unused l seen = true) :
    l.Nodup ∧ ∀ j ∈ l, seen.testBit j = false := by
  induction l generalizing seen with
  | nil => simp
  | cons i l ih =>
    obtain ⟨fresh,tail⟩ := Bool.and_eq_true_iff.mp h
    have clean := ih tail
    constructor
    · apply List.nodup_cons.mpr
      refine ⟨fun hi => ?_,clean.1⟩
      have bad := clean.2 i hi
      simp [Nat.testBit_or] at bad
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hm
      · exact (Bool.not_eq_true' _).mp fresh
      · have z := clean.2 j hm
        rw [Nat.testBit_or] at z
        exact (Bool.or_eq_false_iff.mp z).1

/-- Check that all tiles lie on the board and that every occupied cell is fresh. -/
def verifies (n : ℕ) (data : List ℕ) : Bool :=
  data.all (fits n) && unused (data.flatMap (indices n)) 0

theorem verified_lower (n : ℕ) (data : List ℕ) (h : verifies n data = true) : data.length ≤ a n := by
  obtain ⟨bounds, distinct⟩ := Bool.and_eq_true_iff.mp h
  have clean := (unused_sound distinct).1
  have sep := (List.nodup_flatMap.mp clean).2
  have cell_index {k : ℕ} {p : ℕ×ℕ} (hp : p∈tile n k) : n*p.1+p.2 ∈ indices n k := by
    apply List.mem_map.mpr
    refine ⟨p,?_,rfl⟩
    apply List.mem_toFinset.mp
    rw [physical _ _ _ _ (by omega) (by omega)]
    exact hp
  have separated : (data.map (tile n)).Pairwise Disjoint := by
    apply List.pairwise_map.mpr
    exact sep.imp fun hd => disjoint_left.mpr fun p hs ht => hd (cell_index hs) (cell_index ht)
  have distinct_tiles : (data.map (tile n)).Nodup := by
    apply separated.imp_of_mem
    intro a b ha hb dis eq
    subst b
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    have mem : (k/4/n + 2*(k/2%2), k/4%n) ∈ tile n k := by
      apply mem_union_left
      exact mem_image.mpr ⟨0,by decide,by simp⟩
    exact (disjoint_left.mp dis mem mem)
  let F := (data.map (tile n)).toFinset
  apply (le_csSup (VBoard.bounded n) (a:=data.length))
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · intro s hs
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    obtain ⟨hi,hj⟩ := of_decide_eq_true (List.all_eq_true.mp bounds k hk : fits n k = true)
    exact ⟨_,_,_,_,hi,hj, by omega,by omega,rfl⟩
  · intro a ha b hb hn
    exact separated.forall (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hn
  · simpa [F] using List.toFinset_card_of_nodup distinct_tiles

end VExamples

namespace VExamples
open OMA.S_oeis_a214294

private def placements35 : List ℕ :=
  [6,13,24,37,48,61,72,85,96,110,117,128,142,149,163,173,
   187,197,211,221,235,253,267,307,318,331,342,355,366,379,411,427,
   528,560,571,582,672,686,725,737,748,761,772,785,796,811,822,829,
   846,871,882,893,906,916,930,940,982,989,1000,1027,1038,1055,1066,1086,
   1107,1146,1229,1240,1251,1267,1289,1302,1323,1351,1362,1400,1411,1422,1445,1456,
   1472,1484,1505,1526,1565,1611,1622,1651,1662,1669,1686,1711,1720,1735,1746,1769,
   1780,1822,1829,1840,1868,1907,1926,1947,1986,2006,2031,2040,2069,2080,2091,2107,
   2129,2142,2153,2164,2191,2202,2240,2251,2262,2298,2324,2345,2366,2405,2427,2443,
   2453,2491,2502,2509,2526,2551,2560,2587,2598,2609,2620,2662,2669,2680,2711,2745,
   2759,2787,2819,2844,2862,2890,2909,2920,2931,2947,2969,2982,3005,3016,3047,3080,
   3103,3114,3127,3138,3155,3166,3180,3206,3236,3281,3309,3331,3342,3349,3365,3464,
   3501,3521,3532,3545,3556,3573,3584,3602,3627,3646,3656,3671,3680,3695,3704,3718,
   3728,3749,3760,3771,3782,3795,3806,3819,3830,3843,3854,3867,3878,3894,4021,4046,
   4189,4200,4213,4224,4237,4248,4261,4272,4285,4296,4312,4344,4358,4368,4382,4392,
   4406,4416,4430,4440,4456,4467,4483,4494,4507,4518,4531,4542,4555,4566,4579,4590,
   4600,4611]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem lower35 : 242 ≤ a 35 := by
  have h := verified_lower 35 placements35 (by decide +kernel)
  exact h

end VExamples
