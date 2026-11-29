import BackwardTest
import IntervalFive

/-! STATUS: PARTIAL. Finite obstruction to a two-sided half-integer continuation. -/
namespace HarmonicBlocks.BackFive
open OMA Filter HarmonicBlocks
set_option exponentiation.threshold 1024
private noncomputable abbrev u (n : ℕ) := S_oeis_a225920.a (n+1)+5
private theorem h0 : u 0 = 6 := by decide
private theorem h1 : u 1 = 18 := by
  change sInf {k : ℕ | 1 < qmass 5 1 k} + 5 = 18
  rw [first_least_eq 5 13 (by decide) (by decide +kernel) (by decide +kernel)]
private theorem h2 : u 2 = 53 :=
  registered_five.rational_step (n:=0) h0 h1 (by decide) (by decide +kernel) (by decide +kernel)

theorem obstruction (L : ℝ) (hr : Tendsto (fun n : ℕ => (S_oeis_a225920.a (n+2):ℝ)/(S_oeis_a225920.a (n+1):ℝ)) atTop (nhds L)) :
    ¬ Continuation S_oeis_a225920.a 5 L := by
  obtain ⟨T,ht,hi,hj⟩ := interval_five
  have heq := tendsto_nhds_unique ht hr
  subst T
  have hl : (291222880:ℝ)/100000000 ≤ L := le_trans (by norm_num [digitFive]) hi
  have hh : L ≤ (291222881:ℝ)/100000000 := le_trans hj (by norm_num [digitFive])
  have hp : 0 ≤ L := by linarith
  have hl2 := pow_le_pow_left₀ (by norm_num) hl 2
  have hh2 := pow_le_pow_left₀ hp hh 2
  have hl3 := pow_le_pow_left₀ (by norm_num) hl 3
  have hh3 := pow_le_pow_left₀ hp hh 3
  rintro ⟨t,hgap,hinit,hst⟩
  have ht1 : t 1 = (13:ℝ)/2 := by
    have hx := hinit 1 (by decide) (by decide)
    change t 1 = center (u 0) at hx
    norm_num [h0,center] at hx ⊢
    exact hx
  have ht2 : t 2 = (37:ℝ)/2 := by
    have hx := hinit 2 (by decide) (by decide)
    change t 2 = center (u 1) at hx
    norm_num [h1,center] at hx ⊢
    exact hx
  have ht3 : t 3 = (107:ℝ)/2 := by
    have hx := hinit 3 (by decide) (by decide)
    change t 3 = center (u 2) at hx
    norm_num [h2,center] at hx ⊢
    exact hx
  obtain ⟨zg0,hzg0⟩ := hgap (0)
  have hg0 := hst (0)
  norm_num only [Int.reduceAdd] at hg0
  rw [hzg0,ht1,ht2,ht3] at hg0
  have cutg0 := predecessor (low:=(2:ℤ)) (high:=(2:ℤ)) hg0
    (by norm_num [stencil]; linarith only [hl,hh,hl2,hh2,hl3,hh3])
    (by norm_num [stencil]; linarith only [hl,hh,hl2,hh2,hl3,hh3])
  have zg0eq : zg0 = 2 := by omega
  have tg0eq : t (0) = (5:ℝ)/2 := by rw [hzg0,zg0eq]; norm_num
  obtain ⟨zg1,hzg1⟩ := hgap (-1)
  have hg1 := hst (-1)
  norm_num only [Int.reduceAdd] at hg1
  rw [hzg1,tg0eq,ht1,ht2] at hg1
  have cutg1 := predecessor (low:=(1:ℤ)) (high:=(1:ℤ)) hg1
    (by norm_num [stencil]; linarith only [hl,hh,hl2,hh2,hl3,hh3])
    (by norm_num [stencil]; linarith only [hl,hh,hl2,hh2,hl3,hh3])
  have zg1eq : zg1 = 1 := by omega
  have tg1eq : t (-1) = (3:ℝ)/2 := by rw [hzg1,zg1eq]; norm_num
  obtain ⟨zg2,hzg2⟩ := hgap (-2)
  have hg2 := hst (-2)
  norm_num only [Int.reduceAdd] at hg2
  rw [hzg2,tg1eq,tg0eq,ht1] at hg2
  have cutg2 := predecessor (low:=(2:ℤ)) (high:=(1:ℤ)) hg2
    (by norm_num [stencil]; linarith only [hl,hh,hl2,hh2,hl3,hh3])
    (by norm_num [stencil]; linarith only [hl,hh,hl2,hh2,hl3,hh3])
  omega
end HarmonicBlocks.BackFive
#print axioms HarmonicBlocks.BackFive.obstruction
