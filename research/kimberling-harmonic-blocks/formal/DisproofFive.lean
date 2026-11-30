import Criterion
import QFiveGroup170
import EventualAlways

namespace KimberlingFive

theorem exhausted : SchurCheck.check 15318719306917006333108786073663765526308426855658257801405076510070184875904071668760868406616140248909375262304601545648036745996674061638967591741265177197148134634279158440182300655203825083406937297464850809 61 = true :=
  KFive.exhausted

theorem disproof : ¬ (type_of% @OMA.S_oeis_a225920.main) :=
  HarmonicSchur.five_of_check exhausted

open OMA.S_oeis_a225920 in
theorem no_recurrence : ¬ (∃ d : ℕ, ∃ c : Fin d → ℚ, ∀ n : ℕ, 1 ≤ n →
    (a (n+d) : ℚ) = ∑ i : Fin d, c i * (a (n+i) : ℚ)) := disproof

open OMA.S_oeis_a225920 in
theorem no_eventual_recurrence : ¬ (∃ d : ℕ, ∃ c : Fin d → ℚ, ∃ N : ℕ, ∀ n ≥ N,
    (a (n+d) : ℚ) = ∑ i : Fin d, c i * (a (n+i) : ℚ)) := by
  rintro ⟨d,c,N,h⟩
  obtain ⟨e,b,H⟩ := KimberlingRecurrence.from_tail h
  exact no_recurrence ⟨e,b,fun n _ => H n⟩

#print axioms exhausted
#print axioms no_eventual_recurrence
#print axioms disproof
#print axioms no_recurrence
end KimberlingFive
