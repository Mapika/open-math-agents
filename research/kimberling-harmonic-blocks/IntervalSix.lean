import EndpointReplay

/-! STATUS: PARTIAL. A certified 700-bit interval for a registered harmonic growth factor. -/
namespace HarmonicBlocks
open OMA
set_option exponentiation.threshold 1024
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
private noncomputable abbrev u (n : ℕ) := S_oeis_a225921.a (n+1)+6
private theorem h0 : u 0 = 7 := by decide
private theorem h1 : u 1 = 20 := by decide
private theorem h2 : u 2 = 56 :=
  registered_six.rational_step (n:=0) h0 h1 (by decide) (by decide +kernel) (by decide +kernel)
private theorem h3 : u 3 = 156 :=
  registered_six.rational_step (n:=1) h1 h2 (by decide) (by decide +kernel) (by decide +kernel)
private theorem h4 : u 4 = 433 :=
  registered_six.rational_step (n:=2) h2 h3 (by decide) (by decide +kernel) (by decide +kernel)
def digitSix : ℕ := 14581790705652576772765682038369594118303688163837869683767500796824989712780610044364131691138828659972126116519473173897318367277614501531891660876646368616166354284204227795968909715184388912924326738141111878
private def finalLeft : ℕ := 1873119545727316937050116245708920239245988978305705551317870910256031098747553526475584256991710748364938547684088227995810813638731206782920613316592081520569138222787173051888048670213471460015160742675650356764145260763
private def finalRight : ℕ := 5192534507411259853326464411034679182586340936197039661257456738667257483529720714216652400202334745995263344152440636966712407731123672693436287261459527303307798093473795653685298479676872522335465583004583460541476589353

theorem interval_six : ∃ L : ℝ,
    Filter.Tendsto (fun n : ℕ => (S_oeis_a225921.a (n+2):ℝ)/(S_oeis_a225921.a (n+1):ℝ))
      Filter.atTop (nhds L) ∧ (digitSix:ℝ)/2^700 ≤ L ∧ L ≤ ((digitSix:ℝ)+1)/2^700 := by
  have ht : replayN 497 156 433 = some (finalLeft,finalRight) := by decide +kernel
  have he := registered_six.replayN_sound 497 (n:=3) h3 h4 ht
  obtain ⟨L,C,hL,hC,he0,hb,hl,hr⟩ := registered_six.source_growth
  have hb0 := hb 500
  have ha : u 500 = finalLeft := congrArg Prod.fst he
  have hv : u 501 = finalRight := congrArg Prod.snd he
  have ha' : (S_oeis_a225921.a 501:ℝ)+6 = finalLeft := by exact_mod_cast ha
  have hv' : (S_oeis_a225921.a 502:ℝ)+6 = finalRight := by exact_mod_cast hv
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at hb0
  rw [ha',hv'] at hb0
  refine ⟨L,hr,?_,?_⟩
  · exact le_trans (by norm_num [digitSix,finalLeft,finalRight]) hb0.1
  · exact le_trans hb0.2 (by norm_num [digitSix,finalLeft,finalRight])
end HarmonicBlocks
#print axioms HarmonicBlocks.interval_six
