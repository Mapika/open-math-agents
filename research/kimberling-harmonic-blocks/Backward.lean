import Mathlib

namespace HarmonicBlocks

/-- The second difference with a root of multiplicity two at the growth ratio. -/
def delta (L : ℝ) (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  s (n+2) - 2*L*s (n+1) + L^2*s n

/-- Any unit-spaced extension with Boyd's asymptotic error equation agrees with the
original sequence back to its first index, as soon as it agrees on an infinite tail. -/
theorem extend_backwards (L : ℝ) (hL : 27/10 ≤ L)
    (s t r v : ℕ → ℝ)
    (hs : ∀ n, -(1/4) ≤ delta L s n ∧ delta L s n ≤ 5/4)
    (ht : ∀ n, delta L t n = r n + v n)
    (hr : ∀ n, r n = L * r (n+1))
    (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1)
    (hgap : ∀ n, ∃ z : ℤ, t n - s n = z)
    (N : ℕ) (hN : ∀ n, N ≤ n → t n = s n) : ∀ n, t n = s n := by
  have hLp : 0 < L := by linarith
  have hsep : 5/4 * (1+L) < L^2 := by
    nlinarith [mul_nonneg (show 0 ≤ L-27/10 by linarith) (show 0 ≤ L+1 by linarith)]
  have byDistance : ∀ k n : ℕ, N ≤ n+k → t n = s n := by
    intro k
    induction k with
    | zero =>
      intro n hn
      exact hN n (by omega)
    | succ k ih =>
      intro n hn
      have h1 := ih (n+1) (by omega)
      have h2 := ih (n+2) (by omega)
      have h3 := ih (n+3) (by omega)
      have hNext : delta L t (n+1) = delta L s (n+1) := by
        unfold delta
        simpa only [Nat.add_assoc] using congrArg₂ (· + ·)
          (congrArg₂ (· - ·) h3 (congrArg (fun x => 2*L*x) h2))
          (congrArg (fun x => L^2*x) h1)
      have hRel : delta L t n - delta L s n = L^2*(t n - s n) := by
        unfold delta
        rw [h1, h2]
        ring
      have Rlo : -(5/4) ≤ r (n+1) := by linarith [(hs (n+1)).1,(hv (n+1)).2,ht (n+1)]
      have Rhi : r (n+1) ≤ 5/4 := by linarith [(hs (n+1)).2,(hv (n+1)).1,ht (n+1)]
      have slo := mul_le_mul_of_nonneg_left Rlo hLp.le
      have shi := mul_le_mul_of_nonneg_left Rhi hLp.le
      have hi : L^2*(t n-s n) < L^2 := by linarith [(hr n),(ht n),(hv n).2,(hs n).1]
      have lo : -(L^2) < L^2*(t n-s n) := by linarith [(hr n),(ht n),(hv n).1,(hs n).2]
      have Lpos : 0 < L^2 := sq_pos_of_pos hLp
      obtain ⟨z,hz⟩ := hgap n
      rw [hz] at hi lo
      have zu : (z : ℝ) < 1 := by
        apply (mul_lt_mul_iff_right₀ Lpos).mp
        simpa using hi
      have zl : (-1 : ℝ) < z := by
        apply (mul_lt_mul_iff_right₀ Lpos).mp
        simpa using lo
      have zi : z < 1 := by exact_mod_cast zu
      have zj : -1 < z := by exact_mod_cast zl
      have : z = 0 := by omega
      rw [this] at hz
      simpa using sub_eq_zero.mp (by simpa using hz : t n - s n = 0)
  intro n
  exact byDistance N n (by omega)

end HarmonicBlocks
#print axioms HarmonicBlocks.extend_backwards
