import AllDenominators
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1

/-! Relate primitive multiplicative twists to the merged rational additive-twist target. -/

/-- The exact registered normalized rational additive continuation is equivalent
to the primitive multiplicative continuation on the same strip. -/
theorem RationalTwists.registered_primitive_iff :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1.H2 ↔
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      RationalTwists.PrimitiveContinuations (fun n => (E.LFunction n : ℂ)) := by
  constructor
  · intro h E hE
    exact (RationalTwists.elliptic_twist_iff E).mp (@h E hE)
  · intro h E hE
    exact (RationalTwists.elliptic_twist_iff E).mpr (@h E hE)

#print axioms RationalTwists.registered_primitive_iff
