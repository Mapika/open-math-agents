import BackwardTest
import IntervalSeven

/-! STATUS: PARTIAL. Finite obstruction to a two-sided half-integer continuation. -/
namespace HarmonicBlocks.BackSeven
open OMA Filter HarmonicBlocks
set_option exponentiation.threshold 1024
private noncomputable abbrev u (n : ℕ) := S_oeis_a225922.a (n+1)+7
private theorem h0 : u 0 = 8 := by decide
private theorem h1 : u 1 = 23 := by
  change sInf {k : ℕ | 1 < qmass 7 1 k} + 7 = 23
  rw [first_least_eq 7 16 (by decide) (by decide +kernel) (by decide +kernel)]
private theorem h2 : u 2 = 65 :=
  registered_seven.rational_step (n:=0) h0 h1 (by decide) (by decide +kernel) (by decide +kernel)

theorem obstruction (L : ℝ) (hr : Tendsto (fun n : ℕ => (S_oeis_a225922.a (n+2):ℝ)/(S_oeis_a225922.a (n+1):ℝ)) atTop (nhds L)) :
    ¬ Continuation S_oeis_a225922.a 7 L := by
  obtain ⟨T,ht,hi,hj⟩ := interval_seven
  have heq := tendsto_nhds_unique ht hr
  subst T
  have hl : (280628750:ℝ)/100000000 ≤ L := le_trans (by norm_num [digitSeven]) hi
  have hh : L ≤ (280628751:ℝ)/100000000 := le_trans hj (by norm_num [digitSeven])
  have hp : 0 ≤ L := by linarith
  have hl2 := pow_le_pow_left₀ (by norm_num) hl 2
  have hh2 := pow_le_pow_left₀ hp hh 2
  have hl3 := pow_le_pow_left₀ (by norm_num) hl 3
  have hh3 := pow_le_pow_left₀ hp hh 3
  rintro ⟨t,hgap,hinit,hst⟩
  have ht1 : t 1 = (17:ℝ)/2 := by
    have hx := hinit 1 (by decide) (by decide)
    change t 1 = center (u 0) at hx
    norm_num [h0,center] at hx ⊢
    exact hx
  have ht2 : t 2 = (47:ℝ)/2 := by
    have hx := hinit 2 (by decide) (by decide)
    change t 2 = center (u 1) at hx
    norm_num [h1,center] at hx ⊢
    exact hx
  have ht3 : t 3 = (131:ℝ)/2 := by
    have hx := hinit 3 (by decide) (by decide)
    change t 3 = center (u 2) at hx
    norm_num [h2,center] at hx ⊢
    exact hx
  obtain ⟨zg0,hzg0⟩ := hgap (0)
  have hg0 := hst (0)
  norm_num only [Int.reduceAdd] at hg0
  rw [hzg0,ht1,ht2,ht3] at hg0
  have cutg0 := predecessor (low:=(3:ℤ)) (high:=(2:ℤ)) hg0
    (by norm_num [stencil]; linarith only [hl,hh,hl2,hh2,hl3,hh3])
    (by norm_num [stencil]; linarith only [hl,hh,hl2,hh2,hl3,hh3])
  omega
end HarmonicBlocks.BackSeven
#print axioms HarmonicBlocks.BackSeven.obstruction
