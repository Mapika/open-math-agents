import FullTheta

namespace HannaTaylor
open Filter Topology PowerSeries
theorem coefficient_equivalent :
    Tendsto (fun n : ℕ=>(OMA.S_oeis_a393880.a n : ℝ)*n*Real.log n^2/(1+Real.sqrt 3)^n)
      atTop (𝓝 (Real.pi^2/4)) := by
  obtain ⟨F,g,hF,hg⟩ := full_h1
  have H:=HannaTransfer.full_h2 _ g (Real.pi^2/4) hg
  apply (tendsto_add_atTop_iff_nat 1).mp
  convert H using 1
  ext n
  rw [Hanna.source_coeff F hF]
  push_cast
  ring
end HannaTaylor
