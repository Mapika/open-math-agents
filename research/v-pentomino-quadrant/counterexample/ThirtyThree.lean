import OMAStatements.S_oeis_a214294

/-!
# The counterexample at side 33 for Cibulis’s square packing problem

STATUS: PARTIAL. The lower packing with 214 V-pentominoes is unconditional.
The exact maximum and negation of Zaman’s conjecture follow from the single
finite exclusion of a packing of cardinality 215. The exclusion is left as
an explicit input here. Source: https://oeis.org/A214294 .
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

private def placements33 : List ℕ :=
  [2,9,25,36,49,60,73,84,96,109,120,137,153,167,177,191,
   201,215,226,237,251,279,290,303,314,327,338,365,387,396,538,613,
   624,635,646,666,673,689,700,713,724,737,750,760,781,794,817,831,
   841,855,864,943,954,967,978,995,1006,1029,1040,1068,1141,1152,1166,1176,
   1188,1254,1283,1294,1307,1326,1337,1348,1361,1372,1389,1400,1443,1461,1474,1485,
   1498,1510,1531,1542,1586,1611,1622,1645,1658,1677,1688,1702,1721,1819,1830,1837,
   1859,1870,1891,1902,1905,1927,1937,1980,2005,2016,2043,2052,2063,2074,2099,2118,
   2213,2224,2235,2253,2264,2279,2288,2302,2322,2343,2378,2395,2404,2419,2430,2437,
   2450,2457,2468,2494,2513,2611,2622,2629,2667,2678,2699,2719,2736,2772,2783,2792,
   2813,2824,2835,2844,2855,2866,2891,2908,3005,3016,3027,3061,3072,3094,3114,3142,
   3170,3177,3188,3203,3212,3229,3242,3249,3260,3286,3305,3319,3330,3343,3354,3391,
   3402,3421,3489,3511,3537,3564,3627,3636,3680,3700,3713,3724,3737,3748,3785,3796,
   3816,3831,3841,3855,3865,3879,3899,3909,3922,3933,3947,3967,3978,3991,4002,4015,
   4024,4035,4046,4059,4070,4083]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem near_lower33 : 214 ≤ a 33 := by
  have h := verified_lower 33 placements33 (by decide +kernel)
  exact h

end VExamples

namespace VThirtyThree
open OMA.S_oeis_a214294
/-- The external certificate excludes a packing with exactly 215 physical tiles. -/
def No215 : Prop := ∀ F : Finset (Finset (ℕ×ℕ)), IsPacking 33 F → F.card ≠ 215

theorem exact_value (exclude : No215) : a 33 = 214 := by
  refine Nat.le_antisymm ?_ VExamples.near_lower33
  by_contra! above
  obtain ⟨F,hF,e⟩ := VBoard.maximum_witness 33
  obtain ⟨G,hG,sz⟩ := Finset.exists_subset_card_eq (show 215≤F.card by omega)
  have packed : IsPacking 33 G :=
    ⟨fun v hv => hF.1 v (hG hv),Set.Pairwise.mono (Finset.coe_subset.mpr hG) hF.2⟩
  exact exclude G packed sz

theorem canonical_disproof (exclude : No215) : ¬ (type_of% @OMA.S_oeis_a214294.main) := by
  intro claim
  have wrong : a 33 = 215 := claim 33 (by decide)
  have right := exact_value exclude
  omega
end VThirtyThree
