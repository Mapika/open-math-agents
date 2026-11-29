import Criterion
import QSixGroup050
import EventualAlways

namespace KimberlingSix

theorem exhausted : SchurCheck.check 14581790705652576772765682038369594118303688163837869683767500796824989712780610044364131691138828659972126116519473173897318367277614501531891660876646368616166354284204227795968909715184388912924326738141111878 53 = true :=
  KSix.exhausted

theorem disproof : ¬ (type_of% @OMA.S_oeis_a225921.main) :=
  HarmonicSchur.six_of_check exhausted

open OMA.S_oeis_a225921 in
theorem no_recurrence : ¬ (∃ d : ℕ, ∃ c : Fin d → ℚ, ∃ N : ℕ, ∀ n ≥ N,
    (a (n+d) : ℚ) = ∑ i : Fin d, c i * (a (n+i) : ℚ)) := disproof

open OMA.S_oeis_a225921 in
theorem no_eventual_recurrence : ¬ (∃ d : ℕ, ∃ c : Fin d → ℚ, ∃ N : ℕ, ∀ n ≥ N,
    (a (n+d) : ℚ) = ∑ i : Fin d, c i * (a (n+i) : ℚ)) := by
  rintro ⟨d,c,N,h⟩
  exact no_recurrence ⟨d,c,N,h⟩

#print axioms exhausted
#print axioms no_eventual_recurrence
#print axioms disproof
#print axioms no_recurrence
end KimberlingSix
