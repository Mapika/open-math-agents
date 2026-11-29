import HarmonicBounds

/-! STATUS: PARTIAL. Formal estimates for the strict harmonic chains used by Kimberling.
The index zero here is the first positive endpoint in the source sequence. -/
namespace HarmonicBlocks
open Filter Finset

noncomputable def block (u : ℕ → ℕ) (n : ℕ) : ℝ := mass (u n) (u (n+1))

structure Chain (u : ℕ → ℕ) : Prop where
  first_pos : 0 < u 0
  first_mass : 1 < block u 0
  next (n : ℕ) : u (n+2) = sInf {k : ℕ | block u n < mass (u (n+1)) k}

namespace Chain
variable {u : ℕ → ℕ} (h : Chain u)
include h

theorem positive_large (n : ℕ) : 0 < u n ∧ 1 < block u n := by
  induction n with
  | zero => exact ⟨h.first_pos,h.first_mass⟩
  | succ n ih =>
    have huv : u n < u (n+1) := by
      by_contra! hh
      have hz : block u n = 0 := by simp [block,mass,Ioc_eq_empty_of_le hh]
      linarith [ih.2]
    have hv := ih.1.trans huv
    have hs := overshoot (u (n+1)) hv (block u n) (by linarith [ih.2])
    change 0 < u (n+1) ∧ 1 < mass (u (n+1)) (u (n+2))
    rw [h.next n]
    exact ⟨hv,ih.2.trans hs.2.1⟩

theorem double_lt (n : ℕ) : 2*u n < u (n+1) := by
  have hb := h.positive_large n
  apply grows _ _ hb.1 _ hb.2
  by_contra! hh
  have hz : block u n = 0 := by simp [block,mass,Ioc_eq_empty_of_le hh.le]
  linarith [hb.2]

theorem increment (n : ℕ) : block u n < block u (n+1) ∧
    block u (n+1) ≤ block u n + (u (n+2) : ℝ)⁻¹ := by
  have hs := overshoot (u (n+1)) (h.positive_large _).1 (block u n)
    (by linarith [(h.positive_large n).2])
  change block u n < mass (u (n+1)) (u (n+2)) ∧
    mass (u (n+1)) (u (n+2)) ≤ block u n + (u (n+2) : ℝ)⁻¹
  rw [h.next n]
  exact hs.2

/-- A finite error bound, valid at every index, for the limiting block sum. -/
theorem mass_limit : ∃ B : ℝ, Tendsto (block u) atTop (nhds B) ∧
    ∀ n, block u n ≤ B ∧ B ≤ block u n + (u (n+1) : ℝ)⁻¹ := by
  let upper (n : ℕ) := block u n + (u (n+1) : ℝ)⁻¹
  have hm : Monotone (block u) := monotone_nat_of_le_succ fun n => (h.increment n).1.le
  have ha : Antitone upper := by
    apply antitone_nat_of_succ_le
    intro n
    have h2 : (2:ℝ)*(u (n+1):ℝ) < u (n+2) := by exact_mod_cast h.double_lt (n+1)
    have hp : (0:ℝ) < u (n+1) := by exact_mod_cast (h.positive_large (n+1)).1
    have hq : (0:ℝ) < u (n+2) := by exact_mod_cast (h.positive_large (n+2)).1
    have hi : (2:ℝ) / (u (n+2):ℝ) ≤ 1 / (u (n+1):ℝ) :=
      (div_le_div_iff₀ hq hp).mpr (by linarith)
    dsimp [upper]
    simp only [div_eq_mul_inv,one_mul] at hi
    linarith [(h.increment n).2]
  have hlu (i j : ℕ) : block u i ≤ upper j := by
    calc
      _ ≤ block u (max i j) := hm (le_max_left _ _)
      _ ≤ upper (max i j) := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := ha (le_max_right _ _)
  have hb : BddAbove (Set.range (block u)) := ⟨upper 0, by rintro _ ⟨i,rfl⟩; exact hlu i 0⟩
  exact ⟨_, tendsto_atTop_ciSup hm hb, fun n => ⟨le_ciSup hb n,ciSup_le fun i => hlu i n⟩⟩

end Chain
end HarmonicBlocks
#print axioms HarmonicBlocks.Chain.mass_limit
