import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2
import Mathlib

/-
Note: the reduction file itself already proves this hypothesis, as the theorem
`progression_cover` (random k-colouring, then removal of one point from each
monochromatic three-term progression and an ascending greedy cover of the removed
points by k fresh classes). So this step is discharged by a one-line reference to
that theorem; no mathematics is added here.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2.H1 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2.progression_cover
