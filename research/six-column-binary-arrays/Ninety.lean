import OMAStatements.S_oeis_a172572
namespace BalaMargins
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem one : OMA.S_oeis_a172572.a 1 = 90 := by decide +kernel
end BalaMargins
#print axioms BalaMargins.one
