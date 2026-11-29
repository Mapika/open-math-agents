import ZeroGF
import ZeroSmall
import Large

namespace SphinxZero
open OMA.S_oeis_a366704 PowerSeries

/-- The ordinary generating function for all frames with inner side divisible by three. -/
theorem complete : PowerSeries.mk (fun k : ℕ => (a (3*k) : ℤ)) =
    (830-6990*X-37472*X^2+286400*X^3-624638*X^4+657266*X^5-
      364404*X^6+102636*X^7-12524*X^8+432*X^9) *
      invOfUnit ((1-X)^4*(1-3*X+X^2)*(1-18*X+X^2)) 1 := by
  apply formal_fraction
  intro k hk
  by_cases h : k < 3
  · exact small k h
  · exact large k (by omega) hk

#print axioms complete
end SphinxZero
