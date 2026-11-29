import EndpointReplay

/-! STATUS: PARTIAL. A certified 700-bit interval for a registered harmonic growth factor. -/
namespace HarmonicBlocks
open OMA
set_option exponentiation.threshold 1024
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
private noncomputable abbrev u (n : ℕ) := S_oeis_a225922.a (n+1)+7
private theorem h0 : u 0 = 8 := by decide
private theorem h1 : u 1 = 23 := by
  change sInf {k : ℕ | 1 < qmass 7 1 k} + 7 = 23
  rw [first_least_eq 7 16 (by decide) (by decide +kernel) (by decide +kernel)]
private theorem h2 : u 2 = 65 :=
  registered_seven.rational_step (n:=0) h0 h1 (by decide) (by decide +kernel) (by decide +kernel)
private theorem h3 : u 3 = 183 :=
  registered_seven.rational_step (n:=1) h1 h2 (by decide) (by decide +kernel) (by decide +kernel)
def digitSeven : ℕ := 14761453639611956987177143382741393593794325707079352066237555309337595438911378822181631427374395005135656048431229087736616709530617010176246736210114498107159844040708784984478236438959112874321637392304702916
private def finalLeft : ℕ := 965560867936240702619423085954370230501218254646997626122451121747829748442155158742116453594103016714359652655897098804383607455248042647145872864555169461893096247114040669221427447173243757101282112970614022430179287384453
private def finalRight : ℕ := 2709641396160270974634278548837461999073610166211617322798678496062676135530769147711487654632592214944140453968505133002449261696883910726083582088936703541160450555313406401602628817668952654631125895033683216098141060757354

theorem interval_seven : ∃ L : ℝ,
    Filter.Tendsto (fun n : ℕ => (S_oeis_a225922.a (n+2):ℝ)/(S_oeis_a225922.a (n+1):ℝ))
      Filter.atTop (nhds L) ∧ (digitSeven:ℝ)/2^700 ≤ L ∧ L ≤ ((digitSeven:ℝ)+1)/2^700 := by
  have ht : replayN 498 65 183 = some (finalLeft,finalRight) := by decide +kernel
  have he := registered_seven.replayN_sound 498 (n:=2) h2 h3 ht
  obtain ⟨L,C,hL,hC,he0,hb,hl,hr⟩ := registered_seven.source_growth
  have hb0 := hb 500
  have ha : u 500 = finalLeft := congrArg Prod.fst he
  have hv : u 501 = finalRight := congrArg Prod.snd he
  have ha' : (S_oeis_a225922.a 501:ℝ)+7 = finalLeft := by exact_mod_cast ha
  have hv' : (S_oeis_a225922.a 502:ℝ)+7 = finalRight := by exact_mod_cast hv
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at hb0
  rw [ha',hv'] at hb0
  refine ⟨L,hr,?_,?_⟩
  · exact le_trans (by norm_num [digitSeven,finalLeft,finalRight]) hb0.1
  · exact le_trans hb0.2 (by norm_num [digitSeven,finalLeft,finalRight])
end HarmonicBlocks
#print axioms HarmonicBlocks.interval_seven
