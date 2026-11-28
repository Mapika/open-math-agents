import OMAStatements.S_oeis_a078616
import Mathlib

open OMA.S_oeis_a078616 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078616.main) := by
  intro h
  have h1 := h 1
  have ha : a 1 = 0 := by
    unfold a A010815
    simp only [Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_zero,
      Finset.prod_range_zero]
    ring_nf
    simp [coeff_X_pow, coeff_X, coeff_one]
  have hodd : onesOdd 1 = 1 := by
    simp [onesOdd, Finset.univ_unique, Finset.filter_singleton, Nat.Partition.partition_one_parts]
  have heven : onesEven 1 = 0 := by
    simp [onesEven, Finset.univ_unique, Finset.filter_singleton, Nat.Partition.partition_one_parts]
  rw [ha, hodd, heven] at h1
  norm_num at h1
