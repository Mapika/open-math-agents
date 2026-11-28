import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2
import Mathlib

/-
Comparison of the cyclic and the interval extremal numbers: a subset E of ZMod p without a
k-term progression of nonzero step has at most r k p elements. Lift E to the representatives
1, ..., p; an integer progression with positive step inside [1, p] has step smaller than p,
so it projects to a progression of nonzero step in ZMod p. Elementary; it uses the lemmas
apFree_iff and card_le_r of reduction R3 on main. Primality of p is not used.
-/

namespace E142W

lemma cyclic_le (k p : ℕ) (hk : 2 ≤ k) (hp : 0 < p) (E : Finset (ZMod p))
    (hE : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ Erdos142.r k p := by
  have : NeZero p := ⟨hp.ne'⟩
  have hS : E.image (fun x : ZMod p => x.val + 1) ⊆ Finset.Icc 1 p := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := ZMod.val_lt y
    simp only [Finset.mem_Icc]; omega
  have hcard : (E.image (fun x : ZMod p => x.val + 1)).card = E.card :=
    Finset.card_image_of_injective _
      (fun x y h => ZMod.val_injective p (Nat.add_right_cancel h))
  have hfree : ((E.image (fun x : ZMod p => x.val + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    rw [OMA.R_Erdos142_erdos_142_variants_lower_R3.apFree_iff (by omega)]
    rintro ⟨a, d, hd, hmem⟩
    apply hE
    have ha := Finset.mem_Icc.mp (hS (hmem 0 (by omega)))
    have ha1 := Finset.mem_Icc.mp (hS (hmem 1 (by omega)))
    refine ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), ?_, ?_⟩
    · intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff d p).mp h0
      have := Nat.le_of_dvd hd hdvd
      omega
    · intro i hi
      obtain ⟨y, hy, hyv⟩ := Finset.mem_image.mp (hmem i hi)
      have hv : y.val = (a - 1) + i * d := by
        have hyv' : y.val + 1 = a + i * d := hyv
        omega
      have hy2 : y = ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) := by
        rw [← ZMod.natCast_zmod_val y, hv, Nat.cast_add, Nat.cast_mul]
      rw [← hy2]; exact hy
  have := OMA.R_Erdos142_erdos_142_variants_lower_R3.card_le_r hS hfree
  omega

end E142W

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2.H1 := by
  intro p hp E hE
  exact E142W.cyclic_le 4 p (by norm_num) hp.pos E hE
