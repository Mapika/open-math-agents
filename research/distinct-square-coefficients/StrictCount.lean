import OMAStatements.S_oeis_a369786

/-! The strict increase hypothesis is the square-sequence specialization of Théorème C
in M. Balazard, *Quelques exemples de suites unimodales en théorie des nombres* (1990),
pp. 16–18, attributed there to A. M. Odlyzko and L. B. Richmond (1982). -/
namespace SquareCount

open OMA.S_oeis_a369786 Polynomial Filter
open scoped Topology

/-- A fixed left-edge cutoff, independent of the number of square factors. -/
def StrictHalf : Prop :=
  ∃ A : ℕ, ∀ n j : ℕ, A ≤ j → 1 ≤ j → j ≤ (poly n).natDegree / 2 →
    (poly n).coeff (j - 1) < (poly n).coeff j

private theorem polynomial_data (n : ℕ) :
    poly n ≠ 0 ∧ (poly n).reverse = poly n ∧
    6 * (poly n).natDegree = n * (n+1) * (2*n+1) := by
  induction n with
  | zero => simp [poly, Polynomial.reverse]
  | succ n ih =>
    obtain ⟨hne, hrev, hdeg⟩ := ih
    let k := (n+1)^2
    let q : Polynomial ℕ := 1 + X^k
    have hstep : poly (n+1) = poly n * q := by
      exact Finset.prod_Icc_succ_top (by omega) _
    have hqd : q.natDegree = k := by
      simpa [q, add_comm] using (Polynomial.natDegree_X_pow_add_C (R := ℕ) (n := k) (r := 1))
    have hq : q ≠ 0 := by
      intro h
      simp [h, k] at hqd
      nlinarith
    have hqr : q.reverse = q := by
      rw [Polynomial.reverse, hqd]
      simp [q, Polynomial.reflect_add, Polynomial.revAt_le, add_comm]
    rw [hstep, Polynomial.reverse_mul_of_domain, hrev, hqr, Polynomial.natDegree_mul hne hq, hqd]
    refine ⟨mul_ne_zero hne hq, rfl, ?_⟩
    rw [Nat.mul_add, hdeg]
    dsimp [k]
    ring

theorem symmetric_coeff (n j : ℕ) (hj : j ≤ (poly n).natDegree) :
    (poly n).coeff j = (poly n).coeff ((poly n).natDegree - j) := by
  simpa only [(polynomial_data n).2.1, Polynomial.revAt_le hj] using Polynomial.coeff_reverse (poly n) j

theorem image_bounds {A : ℕ} (n : ℕ)
    (h : ∀ j : ℕ, A ≤ j → 1 ≤ j → j ≤ (poly n).natDegree / 2 →
      (poly n).coeff (j - 1) < (poly n).coeff j) :
    (poly n).natDegree / 2 + 1 - A ≤ a n ∧ a n ≤ (poly n).natDegree / 2 + 1 := by
  classical
  let D := (poly n).natDegree
  let f := (poly n).coeff
  change D/2+1-A ≤ ((Finset.range (D+1)).image f).card ∧
    ((Finset.range (D+1)).image f).card ≤ D/2+1
  constructor
  · have mono : StrictMonoOn f (Set.Icc A (D/2)) :=
      strictMonoOn_of_lt_succ (by infer_instance) (by
        intro j _ hj hj'
        have lo := hj.1
        have hi := hj'.2
        change j+1 ≤ D/2 at hi
        simpa [f] using h (j+1) (by omega) (by omega) hi)
    have inc : (Finset.Icc A (D/2)).image f ⊆ (Finset.range (D+1)).image f := by
      apply Finset.image_subset_image
      intro j hj
      have := (Finset.mem_Icc.mp hj).2
      apply Finset.mem_range.mpr
      omega
    have hc := Finset.card_le_card inc
    rw [Finset.card_image_of_injOn (by simpa using mono.injOn), Nat.card_Icc] at hc
    exact hc
  · have inc : (Finset.range (D+1)).image f ⊆ (Finset.range (D/2+1)).image f := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hj' := Finset.mem_range.mp hj
      by_cases hl : j ≤ D/2
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
      · exact Finset.mem_image.mpr ⟨D-j, Finset.mem_range.mpr (by omega),
          (symmetric_coeff n j (by change j≤D; omega)).symm⟩
    exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans (by simp))

private theorem ratio_bounds {A : ℕ} (n : ℕ) (hn : 1 ≤ n)
    (hab : (poly n).natDegree / 2 + 1 - A ≤ a n ∧ a n ≤ (poly n).natDegree / 2 + 1) :
    1 - (6*(A:ℝ)+10) * (1/(n:ℝ)) ≤ (a n:ℝ)/((n:ℝ)^3/6) ∧
    (a n:ℝ)/((n:ℝ)^3/6) ≤ 1 + (6*(A:ℝ)+10) * (1/(n:ℝ)) := by
  let D := (poly n).natDegree
  have hl : D ≤ 2*(a n) + 2*A := by dsimp [D]; omega
  have hu : 2*(a n) ≤ D+2 := by dsimp [D]; omega
  have hl' : (D:ℝ) ≤ 2*(a n:ℝ) + 2*(A:ℝ) := by exact_mod_cast hl
  have hu' : 2*(a n:ℝ) ≤ (D:ℝ)+2 := by exact_mod_cast hu
  have hd : 6*(D:ℝ) = (n:ℝ)*(n+1)*(2*n+1) := by exact_mod_cast (polynomial_data n).2.2
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < (n:ℝ) := by linarith
  have hxx : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx)]
  have hax := mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (sub_nonneg.mpr (hx.trans hxx))
  constructor
  · field_simp [ne_of_gt hx0]
    nlinarith
  · field_simp [ne_of_gt hx0]
    nlinarith

/-- The registered asymptotic follows from the classical strict coefficient inequality. -/
theorem of_strict_half : StrictHalf → (type_of% @OMA.S_oeis_a369786.main) := by
  rintro ⟨A, hA⟩
  have hn : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · have hz : Tendsto (fun n : ℕ => (6*(A:ℝ)+10)*(1/(n:ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 6*(A:ℝ)+10)).mul tendsto_one_div_atTop_nhds_zero_nat
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hz)
      (by simpa using (tendsto_const_nhds (x := (1:ℝ))).add hz)
    · filter_upwards [hn] with n hn
      simpa [Pi.div_apply] using (ratio_bounds n hn (image_bounds n (hA n))).1
    · filter_upwards [hn] with n hn
      simpa [Pi.div_apply] using (ratio_bounds n hn (image_bounds n (hA n))).2
  · filter_upwards [hn] with n hn
    change (n:ℝ)^3 / 6 ≠ 0
    positivity

end SquareCount
