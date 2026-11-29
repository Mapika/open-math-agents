import ChainGrowth
import ShiftedMass
import OMAStatements.S_oeis_a225920
import OMAStatements.S_oeis_a225921
import OMAStatements.S_oeis_a225922

/-! STATUS: PARTIAL. The three registered harmonic sequences satisfy the same strict
absolute-coordinate chain, including the middle registration's prescribed first pair. -/
namespace HarmonicBlocks
open Finset
private theorem qnonneg (c lo hi : ℕ) : 0 ≤ qmass c lo hi := by
  unfold qmass
  positivity

private theorem next_eq (c lo hi : ℕ) (hc : 0 < c) :
    sInf {k : ℕ | qmass c lo hi < qmass c hi k} + c =
      sInf {j : ℕ | mass (lo+c) (hi+c) < mass (hi+c) j} := by
  rw [shift_least c hi (by omega) _ (qnonneg ..),cast_qmass]

private theorem first (c : ℕ) :
    1 < mass (1+c) (sInf {k : ℕ | 1 < qmass c 1 k} + c) := by
  rw [shift_least c 1 (by omega) 1 (by norm_num)]
  simp only [Rat.cast_one]
  exact (overshoot (1+c) (by omega) 1 (by norm_num)).2.1

open OMA in
theorem registered_five : Chain (fun n => S_oeis_a225920.a (n+1)+5) := by
  let a := S_oeis_a225920.a
  refine ⟨by decide, ?_, ?_⟩
  · exact first 5
  · intro n
    exact next_eq 5 (a (n+1)) (a (n+2)) (by decide)

open OMA in
theorem registered_seven : Chain (fun n => S_oeis_a225922.a (n+1)+7) := by
  let a := S_oeis_a225922.a
  refine ⟨by decide, ?_, ?_⟩
  · exact first 7
  · intro n
    exact next_eq 7 (a (n+1)) (a (n+2)) (by decide)

open OMA.S_oeis_a225921 in
theorem registered_six : Chain (fun n => a (n+1)+6) := by
  have hpair (n : ℕ) : a (n+1) = (pairSeq n).1 := by simp [a]
  refine ⟨by decide, ?_, ?_⟩
  · change 1 < mass (1+6) (14+6)
    rw [← cast_qmass]
    exact_mod_cast (show (1:ℚ) < qmass 6 1 14 by decide +kernel)
  · intro n
    simp only [hpair,block]
    change (sInf {k : ℕ | qmass 6 (pairSeq n).1 (pairSeq n).2 <
        qmass 6 (pairSeq n).2 k}) + 6 = _
    exact next_eq 6 (pairSeq n).1 (pairSeq n).2 (by decide)

end HarmonicBlocks
#print axioms HarmonicBlocks.registered_five
#print axioms HarmonicBlocks.registered_six
#print axioms HarmonicBlocks.registered_seven
