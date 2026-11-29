import GeometricH1
import AllSeeds

/-! Craig Knecht's conjecture on triangular sphinx frames, OEIS A366704.
The geometric contraction supplies an order-sixteen recurrence.
The 45 initial counts are checked against the original unordered tile sets. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a366704.main :=
  KnechtGeometry.source_from_small KnechtSeeds.H2.1 KnechtSeeds.H2.2

#print axioms OMA.solution
