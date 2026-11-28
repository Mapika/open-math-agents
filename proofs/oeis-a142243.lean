import OMAStatements.S_oeis_a142243
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a142243.main) := by
  intro h
  have h3 := h 3 le_rfl
  have e3 : OMA.S_oeis_a142243.s 3 = 106 := by decide
  have e2 : OMA.S_oeis_a142243.s 2 = 20 := by decide
  have e1 : OMA.S_oeis_a142243.s 1 = 4 := by decide
  have e0 : OMA.S_oeis_a142243.s 0 = 1 := by decide
  simp only [show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl,
    show (3 : ℕ) - 3 = 0 from rfl, e3, e2, e1, e0] at h3
  norm_num at h3
