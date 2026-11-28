import OMAStatements.S_oeis_a207642
import Mathlib

open OMA.S_oeis_a207642 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a207642.main) := by
  intro h
  have h3 := h 3 (by norm_num)
  have ha : a 3 = 1 := by
    unfold a
    simp only [Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_zero,
      Finset.prod_range_zero]
    ring_nf
    simp [coeff_X_pow, coeff_X, coeff_one]
  have hb : 1 < b 3 := by
    unfold b
    rw [Finset.one_lt_card]
    let p2 : Nat.Partition 3 := ⟨{2, 1}, by
      intro i hi
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
      omega, by decide⟩
    refine ⟨Nat.Partition.indiscrete 3, ?_, p2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.Partition.indiscrete_parts]
      decide
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, p2]
      decide
    · intro heq
      have := congrArg Nat.Partition.parts heq
      simp only [Nat.Partition.indiscrete_parts, p2] at this
      revert this
      decide
  omega
