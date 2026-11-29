import IntervalFive
import Curvature

/-! STATUS: PARTIAL. Uniform and asymptotic second-difference bounds for the registered sequence. -/
namespace HarmonicBlocks.CurveFive
open OMA Filter HarmonicBlocks
set_option exponentiation.threshold 1024
noncomputable abbrev shiftedEndpoint (n : ℕ) := S_oeis_a225920.a (n+1)+5
local notation "u" => shiftedEndpoint
private theorem h0 : u 0 = 6 := by decide
private theorem h1 : u 1 = 18 := by
  change sInf {k : ℕ | 1 < qmass 5 1 k} + 5 = 18
  rw [first_least_eq 5 13 (by decide) (by decide +kernel) (by decide +kernel)]
private theorem h2 : u 2 = 53 :=
  registered_five.rational_step (n:=0) h0 h1 (by decide) (by decide +kernel) (by decide +kernel)
private theorem h3 : u 3 = 155 :=
  registered_five.rational_step (n:=1) h1 h2 (by decide) (by decide +kernel) (by decide +kernel)

private theorem h4 : u 4 = 452 :=
  registered_five.checked_step (n:=2) h2 h3 (by decide +kernel)
private theorem h5 : u 5 = 1317 :=
  registered_five.checked_step (n:=3) h3 h4 (by decide +kernel)
theorem curvature : ∃ L : ℝ,
    Tendsto (fun n : ℕ => (S_oeis_a225920.a (n+2):ℝ)/(S_oeis_a225920.a (n+1):ℝ)) atTop (nhds L) ∧
    27/10 ≤ L ∧ (∀ n, -(1/4) ≤ delta L (fun i => center (u i)) n ∧
      delta L (fun i => center (u i)) n ≤ 5/4) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε ≤ delta L (fun i => center (u i)) n ∧
      delta L (fun i => center (u i)) n ≤ 1+ε := by
  obtain ⟨L',C',_,_,_,hb',_,hr'⟩ := registered_five.source_growth
  obtain ⟨T,ht,hi,hj⟩ := interval_five
  have eq' := tendsto_nhds_unique hr' ht
  subst T
  have h1r : (291222880:ℝ)/100000000 ≤ L' := le_trans (by norm_num [digitFive]) hi
  have h2r : L' ≤ (291222881:ℝ)/100000000 := le_trans hj (by norm_num [digitFive])
  have h3r : L' ≤ 3 := by linarith
  have hb0 (n) : ((u (n+1):ℝ)+1)/((u n:ℝ)+1) ≤ L' ∧ L' ≤ ((u (n+1):ℝ)+2)/(u n:ℝ) := by
    simpa only [shiftedEndpoint,Nat.cast_add,Nat.cast_ofNat] using hb' n
  refine ⟨L',hr',by linarith,?_,fun ε hε => registered_five.curvature_eventually h3r hb0 ε hε⟩
  intro n
  by_cases hn : 4 ≤ n
  · have hm : Monotone u := monotone_nat_of_le_succ fun i => by have hh : 2*u i < u (i+1) := registered_five.double_lt i; omega
    have hg := hm hn
    rw [h4] at hg
    exact registered_five.curvature_late (n:=n) h3r hb0 (by change 164 ≤ u n; omega)
  · have hn' : n ≤ 3 := by omega
    interval_cases n <;> unfold delta <;> norm_num only [Nat.reduceAdd] <;>
      simp only [h0,h1,h2,h3,h4,h5,center,Nat.cast_ofNat] <;>
      exact delta_window (by norm_num) (by norm_num) (by norm_num) h1r h2r (by norm_num) (by norm_num)
end HarmonicBlocks.CurveFive
#print axioms HarmonicBlocks.CurveFive.curvature
