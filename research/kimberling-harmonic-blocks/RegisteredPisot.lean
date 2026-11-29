import SourceExtension
import CanonicalDichotomy
import FromTail
import CurveFive
import CurveSix
import CurveSeven
import BackFive
import BackSix
import BackSeven
/-! STATUS: PARTIAL. For all three original harmonic registrations, any rational linear recurrence
forces the actual consecutive-term ratio limit to be a Pisot number in the specified 700-bit interval.
This eliminates every Salem possibility. The written all-degree Pisot exclusion is a separate step. -/
namespace HarmonicSpectral
open Filter HarmonicBlocks

def RawLimit (a : ℕ → ℕ) (L : ℝ) := Tendsto (fun n : ℕ => (a (n+2):ℝ)/(a (n+1):ℝ)) atTop (nhds L)

def ForwardCurvature (a : ℕ → ℕ) (c : ℕ) : Prop := ∃ L : ℝ, RawLimit a L ∧
    27/10 ≤ L ∧ (∀ n, -(1/4) ≤ delta L (fun i => center (a (i+1)+c)) n ∧
      delta L (fun i => center (a (i+1)+c)) n ≤ 5/4) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε ≤ delta L (fun i => center (a (i+1)+c)) n ∧
      delta L (fun i => center (a (i+1)+c)) n ≤ 1+ε

def EnclosedPisot (a : ℕ → ℕ) (digit : ℕ) : Prop := ∃ L : ℝ,
    2 < L ∧ RawLimit a L ∧ (digit:ℝ)/2^700 ≤ L ∧ L ≤ ((digit:ℝ)+1)/2^700 ∧
    IsIntegral ℤ (L:ℂ) ∧ ∀ z : ℂ, IsConjRoot ℚ (L:ℂ) z → z ≠ (L:ℂ) → ‖z‖ < 1

private theorem only_pisot {a : ℕ → ℕ} {c digit : ℕ} (hr : Eventual a) (hg : Growth a c)
    (hc : ForwardCurvature a c)
    (hi : ∃ L : ℝ, RawLimit a L ∧ (digit:ℝ)/2^700 ≤ L ∧ L ≤ ((digit:ℝ)+1)/2^700)
    (hno : ∀ L : ℝ, RawLimit a L → ¬ Continuation a c L) : EnclosedPisot a digit := by
  obtain ⟨L,hL,_,hlim,halg,hconj⟩ := of_growth hr hg
  obtain ⟨L',hlim',h27,hD,hE⟩ := hc
  obtain ⟨T,ht,hlo,hhi⟩ := hi
  have heq := tendsto_nhds_unique hlim hlim'
  have heq' := tendsto_nhds_unique hlim ht
  subst L'
  subst T
  refine ⟨L,hL,hlim,hlo,hhi,halg,?_⟩
  rcases hconj with hstrict | ⟨_,hinv,hpair⟩
  · exact hstrict
  · obtain ⟨N,t,b,d,U,f,hu,ha,hex⟩ := two_sided_source hr hg hlim hinv hpair
    exact (hno L hlim (continuation_of_expansion h27 _ (fun _ => rfl) hD hE
      t b d U f hu ha hex)).elim

theorem three_pisot :
    ((type_of% @OMA.S_oeis_a225920.main) → EnclosedPisot OMA.S_oeis_a225920.a digitFive) ∧
    ((type_of% @OMA.S_oeis_a225921.main) → EnclosedPisot OMA.S_oeis_a225921.a digitSix) ∧
    ((type_of% @OMA.S_oeis_a225922.main) → EnclosedPisot OMA.S_oeis_a225922.a digitSeven) :=
  ⟨fun h => only_pisot (source_five h) registered_growth.1 CurveFive.curvature interval_five BackFive.obstruction,
   fun h => only_pisot (source_six.mp h) registered_growth.2.1 CurveSix.curvature interval_six BackSix.obstruction,
   fun h => only_pisot (source_seven h) registered_growth.2.2 CurveSeven.curvature interval_seven BackSeven.obstruction⟩

end HarmonicSpectral
#print axioms HarmonicSpectral.three_pisot
