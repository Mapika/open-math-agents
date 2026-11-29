import Criterion
import QSevenGroup060
import EventualAlways

namespace KimberlingSeven

theorem exhausted : SchurCheck.check 14761453639611956987177143382741393593794325707079352066237555309337595438911378822181631427374395005135656048431229087736616709530617010176246736210114498107159844040708784984478236438959112874321637392304702916 56 = true :=
  KSeven.exhausted

theorem disproof : ¬ (type_of% @OMA.S_oeis_a225922.main) :=
  HarmonicSchur.seven_of_check exhausted

open OMA.S_oeis_a225922 in
theorem no_recurrence : ¬ (∃ d : ℕ, ∃ c : Fin d → ℚ, ∀ n : ℕ, 1 ≤ n →
    (a (n+d) : ℚ) = ∑ i : Fin d, c i * (a (n+i) : ℚ)) := disproof

open OMA.S_oeis_a225922 in
theorem no_eventual_recurrence : ¬ (∃ d : ℕ, ∃ c : Fin d → ℚ, ∃ N : ℕ, ∀ n ≥ N,
    (a (n+d) : ℚ) = ∑ i : Fin d, c i * (a (n+i) : ℚ)) := by
  rintro ⟨d,c,N,h⟩
  obtain ⟨e,b,H⟩ := KimberlingRecurrence.from_tail h
  exact no_recurrence ⟨e,b,fun n _ => H n⟩

#print axioms exhausted
#print axioms no_eventual_recurrence
#print axioms disproof
#print axioms no_recurrence
end KimberlingSeven
