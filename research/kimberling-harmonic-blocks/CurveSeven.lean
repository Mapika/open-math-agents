import IntervalSeven
import Curvature

/-! STATUS: PARTIAL. Uniform and asymptotic second-difference bounds for the registered sequence. -/
namespace HarmonicBlocks.CurveSeven
open OMA Filter HarmonicBlocks
set_option exponentiation.threshold 1024
noncomputable abbrev shiftedEndpoint (n : ℕ) := S_oeis_a225922.a (n+1)+7
local notation "u" => shiftedEndpoint
private theorem h0 : u 0 = 8 := by decide
private theorem h1 : u 1 = 23 := by
  change sInf {k : ℕ | 1 < qmass 7 1 k} + 7 = 23
  rw [first_least_eq 7 16 (by decide) (by decide +kernel) (by decide +kernel)]
private theorem h2 : u 2 = 65 :=
  registered_seven.rational_step (n:=0) h0 h1 (by decide) (by decide +kernel) (by decide +kernel)
private theorem h3 : u 3 = 183 :=
  registered_seven.rational_step (n:=1) h1 h2 (by decide) (by decide +kernel) (by decide +kernel)

private theorem h4 : u 4 = 514 :=
  registered_seven.checked_step (n:=2) h2 h3 (by decide +kernel)
private theorem h5 : u 5 = 1443 :=
  registered_seven.checked_step (n:=3) h3 h4 (by decide +kernel)
theorem curvature : ∃ L : ℝ,
    Tendsto (fun n : ℕ => (S_oeis_a225922.a (n+2):ℝ)/(S_oeis_a225922.a (n+1):ℝ)) atTop (nhds L) ∧
    27/10 ≤ L ∧ (∀ n, -(1/4) ≤ delta L (fun i => center (u i)) n ∧
      delta L (fun i => center (u i)) n ≤ 5/4) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε ≤ delta L (fun i => center (u i)) n ∧
      delta L (fun i => center (u i)) n ≤ 1+ε := by
  obtain ⟨L',C',_,_,_,hb',_,hr'⟩ := registered_seven.source_growth
  obtain ⟨T,ht,hi,hj⟩ := interval_seven
  have eq' := tendsto_nhds_unique hr' ht
  subst T
  have h1r : (280628750:ℝ)/100000000 ≤ L' := le_trans (by norm_num [digitSeven]) hi
  have h2r : L' ≤ (280628751:ℝ)/100000000 := le_trans hj (by norm_num [digitSeven])
  have h3r : L' ≤ 3 := by linarith
  have hb0 (n) : ((u (n+1):ℝ)+1)/((u n:ℝ)+1) ≤ L' ∧ L' ≤ ((u (n+1):ℝ)+2)/(u n:ℝ) := by
    simpa only [shiftedEndpoint,Nat.cast_add,Nat.cast_ofNat] using hb' n
  refine ⟨L',hr',by linarith,?_,fun ε hε => registered_seven.curvature_eventually h3r hb0 ε hε⟩
  intro n
  by_cases hn : 4 ≤ n
  · have hm : Monotone u := monotone_nat_of_le_succ fun i => by have hh : 2*u i < u (i+1) := registered_seven.double_lt i; omega
    have hg := hm hn
    rw [h4] at hg
    exact registered_seven.curvature_late (n:=n) h3r hb0 (by change 164 ≤ u n; omega)
  · have hn' : n ≤ 3 := by omega
    interval_cases n <;> unfold delta <;> norm_num only [Nat.reduceAdd] <;>
      simp only [h0,h1,h2,h3,h4,h5,center,Nat.cast_ofNat] <;>
      exact delta_window (by norm_num) (by norm_num) (by norm_num) h1r h2r (by norm_num) (by norm_num)
end HarmonicBlocks.CurveSeven
#print axioms HarmonicBlocks.CurveSeven.curvature
