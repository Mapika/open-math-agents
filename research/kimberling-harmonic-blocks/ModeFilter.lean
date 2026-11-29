import UnitReturns
import BackwardTest

/-! STATUS: PARTIAL. Filtering a reciprocal spectral expansion at its real growth rate. -/
namespace HarmonicSpectral
open Filter Topology Finset
open HarmonicBlocks

def dz (L : ℝ) (t : ℤ → ℝ) (k : ℤ) := t (k+2) - 2*L*t (k+1) + L^2*t k

private theorem unit_filter (T : Finset ℂ) (f : ℂ → ℂ) (hu : ∀ z ∈ T, ‖z‖ = 1)
    (L : ℂ) (k : ℤ) : unitSum T f (k+2) - 2*L*unitSum T f (k+1)+L^2*unitSum T f k =
      unitSum T (fun z => f z*(z-L)^2) k := by
  unfold unitSum
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  have h0 : z ≠ 0 := by intro h; simpa [h] using hu z hz
  rw [zpow_add₀ h0,zpow_add₀ h0]
  norm_num
  ring

theorem modes_filtered {t : ℤ → ℤ} {L : ℝ} (hL : 1 < L) (shift : ℝ)
    (b d : ℂ) (T : Finset ℂ) (f : ℂ → ℂ) (hu : ∀ z ∈ T, ‖z‖ = 1)
    (he : ∀ k : ℤ, (t k:ℂ) = b*(L:ℂ)^k + d*((L:ℂ)⁻¹)^k + unitSum T f k) :
    ∃ R B : ℝ, ∃ g : ℂ → ℂ, ∀ k : ℤ,
      dz L (fun i => (t i:ℝ)+shift) k = R*(L⁻¹)^k + B + (unitSum T g k).re := by
  let l : ℂ := L
  have hp : 0 < L := by linarith
  have h0 : l ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  let d' := d*(l⁻¹-l)^2
  let g (z : ℂ) := f z*(z-l)^2
  refine ⟨d'.re,shift*(1-L)^2,g,?_⟩
  intro k
  have ht : (t (k+2):ℂ) - 2*l*(t (k+1):ℂ) + l^2*(t k:ℂ) =
      d'*(l⁻¹)^k + unitSum T g k := by
    rw [he,he,he]
    have hs := unit_filter T f hu l k
    dsimp only [g,d']
    change b*l^(k+2)+ d*(l⁻¹)^(k+2) + _ - 2*l*(b*l^(k+1)+d*(l⁻¹)^(k+1)+_) +
      l^2*(b*l^k+d*(l⁻¹)^k+_) = _
    rw [zpow_add₀ h0,zpow_add₀ (inv_ne_zero h0),zpow_add₀ h0,zpow_add₀ (inv_ne_zero h0)]
    norm_num only [zpow_ofNat,zpow_one] at *
    linear_combination hs
  have rr := congrArg Complex.re ht
  change ((t (k+2):ℝ)+shift) - 2*L*((t (k+1):ℝ)+shift) + L^2*((t k:ℝ)+shift) = _
  have hcast : (l⁻¹)^k = ((L⁻¹)^k : ℝ) := by simp [l]
  rw [hcast] at rr
  dsimp only [l] at rr
  simp only [Complex.add_re,Complex.sub_re,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im] at rr
  norm_num at rr
  simp only [inv_zpow]
  linear_combination rr

end HarmonicSpectral
#print axioms HarmonicSpectral.modes_filtered
