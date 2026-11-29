import Mathlib

/-! Finite Eulerian tight orientations with no transitive triangle have tight converses
(Guo–Kang–Zwaneveld, Problem 8.3, under the triangle-free hypothesis). The proof counts
degrees along arcs to obtain local equality without decomposing connected components. -/

namespace TightConverse
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def incoming (L : V → Finset V) (v : V) : Finset V := univ.filter (v ∈ L ·)
def strictSecond (L : V → Finset V) (v : V) := (L v).biUnion L \ L v

theorem converse_tight (L : V → Finset V)
    (balance : ∀ v, (incoming L v).card = (L v).card)
    (noTri : ∀ u v w, v ∈ L u → w ∈ L v → w ∉ L u)
    (tight : ∀ u, (strictSecond L u).card ≤ (L u).card) :
    ∀ u, (strictSecond (incoming L) u).card = (incoming L u).card := by
  classical
  let d (v : V) := (L v).card
  have sub {x y : V} (e : y ∈ L x) : L y ⊆ strictSecond L x :=
    fun w hw => mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨y,e,hw⟩,noTri _ _ _ e hw⟩
  have drop {x y : V} (e : y ∈ L x) : d y ≤ d x :=
    (card_le_card (sub e)).trans (tight x)
  have sums : (∑ x, ∑ y ∈ L x, d y) = ∑ x, ∑ _y ∈ L x, d x := by
    calc
      _ = ∑ x, ∑ y : V, if y ∈ L x then d y else 0 := by
        apply sum_congr rfl
        intro x _
        rw [←sum_filter]
        simp
      _ = ∑ y, ∑ x ∈ incoming L y, d y := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        unfold incoming
        rw [sum_filter]
      _ = _ := by simp [balance]
  have localEq {x y : V} (e : y ∈ L x) : d y = d x := by
    have per := (sum_eq_sum_iff_of_le (fun x (_ : x ∈ (univ : Finset V)) =>
      sum_le_sum (fun y (hy : y ∈ L x) => drop hy))).mp sums x (mem_univ x)
    exact (sum_eq_sum_iff_of_le (fun w (hw : w ∈ L x) => drop hw)).mp per y e
  have equal {x y : V} (e : y ∈ L x) : L y = strictSecond L x := by
    apply eq_of_subset_of_card_le (sub e)
    exact (tight x).trans (localEq e).ge
  have middle {x y z : V} (a : y ∈ L x) (b : z ∈ L y) : L x = incoming L z := by
    apply eq_of_subset_of_card_le
    · intro w hw
      have eq : L y = L w := (equal a).trans (equal hw).symm
      exact mem_filter.mpr ⟨mem_univ _,eq ▸ b⟩
    · rw [balance]
      exact ((localEq b).trans (localEq a)).le
  intro v
  by_cases empty : incoming L v = ∅
  · simp [strictSecond,empty]
  obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr empty
  have edge : v ∈ L y := (mem_filter.mp hy).2
  have eq : strictSecond (incoming L) v = incoming L y := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,hz,hxz⟩ := mem_biUnion.mp (mem_sdiff.mp hx).1
      have hmid := middle (mem_filter.mp hxz).2 (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_univ _,hmid.symm ▸ hy⟩
    · intro hx
      apply mem_sdiff.mpr
      exact ⟨mem_biUnion.mpr ⟨y,hy,hx⟩,fun h =>
        noTri _ _ _ (mem_filter.mp hx).2 edge (mem_filter.mp h).2⟩
  rw [eq,balance,balance]
  exact (localEq edge).symm

end TightConverse
