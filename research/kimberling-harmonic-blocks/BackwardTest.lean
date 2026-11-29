import Curvature
/-! STATUS: PARTIAL. An adjacent pair of Boyd residual constraints bounds one predecessor. -/
namespace HarmonicBlocks

def stencil (L a b c d : ℝ) : ℝ := (c-2*L*b+L^2*a) - L*(d-2*L*c+L^2*b)

theorem stencil_necessary {L a b c d r r' : ℝ} (hL : 0 ≤ L) (hr : r=L*r')
    (h0 : 0 ≤ c-2*L*b+L^2*a-r ∧ c-2*L*b+L^2*a-r ≤ 1)
    (h1 : 0 ≤ d-2*L*c+L^2*b-r' ∧ d-2*L*c+L^2*b-r' ≤ 1) :
    -L ≤ stencil L a b c d ∧ stencil L a b c d ≤ 1 := by
  have ha := mul_nonneg hL h1.1
  have hb := mul_le_mul_of_nonneg_left h1.2 hL
  unfold stencil
  constructor <;> nlinarith only [ha,hb,h0.1,h0.2,hr]

private theorem stencil_mono (L b c d : ℝ) : Monotone (fun a => stencil L a b c d) := by
  intro a a' haa
  unfold stencil
  linarith [mul_le_mul_of_nonneg_left haa (sq_nonneg L)]

theorem predecessor {L b c d : ℝ} {z low high : ℤ}
    (hg : -L ≤ stencil L ((z:ℝ)+1/2) b c d ∧ stencil L ((z:ℝ)+1/2) b c d ≤ 1)
    (hl : stencil L ((low:ℝ)-1+1/2) b c d < -L)
    (hh : 1 < stencil L ((high:ℝ)+1+1/2) b c d) : low ≤ z ∧ z ≤ high := by
  constructor
  · by_contra! he
    have hz : (z:ℝ) ≤ (low:ℝ)-1 := by exact_mod_cast (show z ≤ low-1 by omega)
    have h := stencil_mono L b c d (show (z:ℝ)+1/2 ≤ (low:ℝ)-1+1/2 by linarith)
    linarith [hg.1]
  · by_contra! he
    have hz : (high:ℝ)+1 ≤ (z:ℝ) := by exact_mod_cast (show high+1 ≤ z by omega)
    have h := stencil_mono L b c d (show (high:ℝ)+1+1/2 ≤ (z:ℝ)+1/2 by linarith)
    linarith [hg.2]

/-- A continuation matches the first three actual terms and obeys a necessary
inequality for the proposed backward model at every integer. -/
def Continuation (a : ℕ → ℕ) (c : ℕ) (L : ℝ) : Prop :=
  ∃ t : ℤ → ℝ, (∀ i, ∃ z : ℤ, t i = (z:ℝ)+1/2) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ 3 → t (i:ℤ) = center (a i+c)) ∧
    ∀ i : ℤ, -L ≤ stencil L (t i) (t (i+1)) (t (i+2)) (t (i+3)) ∧
      stencil L (t i) (t (i+1)) (t (i+2)) (t (i+3)) ≤ 1

end HarmonicBlocks
#print axioms HarmonicBlocks.predecessor
