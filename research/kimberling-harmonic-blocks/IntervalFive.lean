import EndpointReplay

/-! STATUS: PARTIAL. A certified 700-bit interval for a registered harmonic growth factor. -/
namespace HarmonicBlocks
open OMA
set_option exponentiation.threshold 1024
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
private noncomputable abbrev u (n : ℕ) := S_oeis_a225920.a (n+1)+5
private theorem h0 : u 0 = 6 := by decide
private theorem h1 : u 1 = 18 := by
  change sInf {k : ℕ | 1 < qmass 5 1 k} + 5 = 18
  rw [first_least_eq 5 13 (by decide) (by decide +kernel) (by decide +kernel)]
private theorem h2 : u 2 = 53 :=
  registered_five.rational_step (n:=0) h0 h1 (by decide) (by decide +kernel) (by decide +kernel)
private theorem h3 : u 3 = 155 :=
  registered_five.rational_step (n:=1) h1 h2 (by decide) (by decide +kernel) (by decide +kernel)
def digitFive : ℕ := 15318719306917006333108786073663765526308426855658257801405076510070184875904071668760868406616140248909375262304601545648036745996674061638967591741265177197148134634279158440182300655203825083406937297464850809
private def finalLeft : ℕ := 81528967887294531546310381710031522539482452659133651503323917383678851187312666263481865037759089058757094178543778040659912591407194009040866985758074210622460193284563529622753216567403328418027127063685867538030716187278444629619
private def finalRight : ℕ := 237431008974593882317261790675602125548535741467478007985980552644362523205215139271892176888430752586499537408365427418249745202274672194152058656523145225641276902692232049902094026684300510887258102039618275484744742396309729214965

theorem interval_five : ∃ L : ℝ,
    Filter.Tendsto (fun n : ℕ => (S_oeis_a225920.a (n+2):ℝ)/(S_oeis_a225920.a (n+1):ℝ))
      Filter.atTop (nhds L) ∧ (digitFive:ℝ)/2^700 ≤ L ∧ L ≤ ((digitFive:ℝ)+1)/2^700 := by
  have ht : replayN 498 53 155 = some (finalLeft,finalRight) := by decide +kernel
  have he := registered_five.replayN_sound 498 (n:=2) h2 h3 ht
  obtain ⟨L,C,hL,hC,he0,hb,hl,hr⟩ := registered_five.source_growth
  have hb0 := hb 500
  have ha : u 500 = finalLeft := congrArg Prod.fst he
  have hv : u 501 = finalRight := congrArg Prod.snd he
  have ha' : (S_oeis_a225920.a 501:ℝ)+5 = finalLeft := by exact_mod_cast ha
  have hv' : (S_oeis_a225920.a 502:ℝ)+5 = finalRight := by exact_mod_cast hv
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at hb0
  rw [ha',hv'] at hb0
  refine ⟨L,hr,?_,?_⟩
  · exact le_trans (by norm_num [digitFive,finalLeft,finalRight]) hb0.1
  · exact le_trans hb0.2 (by norm_num [digitFive,finalLeft,finalRight])
end HarmonicBlocks
#print axioms HarmonicBlocks.interval_five
