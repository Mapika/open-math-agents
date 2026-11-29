import HarmonicBounds
/-! STATUS: PARTIAL. Shifted rational block sums and their least endpoints in absolute coordinates. -/
namespace HarmonicBlocks
open Finset

def qmass (c lo hi : ℕ) : ℚ := ∑ j ∈ Ioc lo hi, 1 / ((j : ℚ) + c)

theorem cast_qmass (c lo hi : ℕ) : ((qmass c lo hi : ℚ) : ℝ) = mass (lo+c) (hi+c) := by
  unfold qmass mass
  rw [Rat.cast_sum]
  simp only [one_div]
  simp_rw [← Ico_add_one_add_one_eq_Ioc]
  convert sum_Ico_add' (fun j : ℕ => (j : ℝ)⁻¹) (lo+1) (hi+1) c using 1 <;>
    simp [Nat.cast_add, Nat.add_right_comm]

theorem shift_least (c lo : ℕ) (hpos : 0 < lo+c) (b : ℚ) (hb : 0 ≤ b) :
    sInf {k : ℕ | b < qmass c lo k} + c =
      sInf {j : ℕ | (b:ℝ) < mass (lo+c) j} := by
  let w := sInf {j : ℕ | (b:ℝ) < mass (lo+c) j}
  have hw := overshoot (lo+c) hpos (b:ℝ) (by exact_mod_cast hb)
  have hwc : c ≤ w := by have := hw.1; change lo+c < w at this; omega
  have hwlt : (b:ℝ) < mass (lo+c) w := hw.2.1
  have hm (k : ℕ) : b < qmass c lo k ↔ (b:ℝ) < mass (lo+c) (k+c) := by
    rw [← cast_qmass]
    exact_mod_cast Iff.rfl
  have hmem : w-c ∈ {k : ℕ | b < qmass c lo k} :=
    (hm _).mpr (by simpa [Nat.sub_add_cancel hwc] using hwlt)
  have hlow := Nat.sInf_le hmem
  have hab := Nat.sInf_mem (Set.nonempty_of_mem hmem)
  have hup := Nat.sInf_le (s := {j : ℕ | (b:ℝ) < mass (lo+c) j}) ((hm _).mp hab)
  change _ = w
  change w ≤ _ at hup
  omega

end HarmonicBlocks
#print axioms HarmonicBlocks.shift_least
