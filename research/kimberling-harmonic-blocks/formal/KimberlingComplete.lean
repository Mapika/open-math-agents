import DisproofFive
import DisproofSix
import DisproofSeven

namespace Kimberling

theorem disproofs :
    (¬ (type_of% @OMA.S_oeis_a225920.main)) ∧
    (¬ (type_of% @OMA.S_oeis_a225921.main)) ∧
    (¬ (type_of% @OMA.S_oeis_a225922.main)) :=
  ⟨KimberlingFive.disproof, KimberlingSix.disproof, KimberlingSeven.disproof⟩

theorem no_eventual_recurrences :
    ∀ a ∈ [OMA.S_oeis_a225920.a, OMA.S_oeis_a225921.a, OMA.S_oeis_a225922.a],
      ¬ ∃ d : ℕ, ∃ c : Fin d → ℚ, ∃ N : ℕ, ∀ n ≥ N,
          (a (n + d) : ℚ) = ∑ i : Fin d, c i * (a (n + i) : ℚ) := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact KimberlingFive.no_eventual_recurrence
  · exact KimberlingSix.no_eventual_recurrence
  · exact KimberlingSeven.no_eventual_recurrence

end Kimberling
#print axioms Kimberling.disproofs
#print axioms Kimberling.no_eventual_recurrences
