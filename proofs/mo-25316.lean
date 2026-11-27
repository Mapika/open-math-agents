import OMAStatements.S_mo_25316

/-! STATUS: NEW

Ady asks whether every self-map of an infinite-dimensional real Hilbert space
has the same square as some hemicontinuous self-map.
Source: https://mathoverflow.net/questions/25316

Ady observed the obstruction on the real axis and fedja gave a counting
argument in finite dimension. To force a root in the ambient Hilbert space
to preserve a particular line, we realize that line as the image of the square.
The restriction of the square to this line has a jump at zero. Bhat and
Gopalakrishna use range invariance for general iterative roots in
Theorem 2.6 of "Iterative square roots of functions" (2022).
Credit: @Mapika. -/

namespace HemiSquare

private abbrev H := lp (fun _ : ℕ => ℝ) 2

private lemma infinite_dim : ¬ FiniteDimensional ℝ H := by
  intro h
  let b : HilbertBasis ℕ ℝ H := .ofRepr (LinearIsometryEquiv.refl ℝ _)
  have : Finite ℕ := b.orthonormal.linearIndependent.finite
  exact not_finite ℕ

private noncomputable def jump (t : ℝ) : ℝ := if t < 0 then t else t - 1

private lemma jump_onto : Function.Surjective jump := by
  intro t
  by_cases ht : t < 0
  · exact ⟨t, if_pos ht⟩
  · exact ⟨t + 1, by simp [jump, show ¬ t + 1 < 0 by linarith]⟩

private lemma square_jump : ¬ Continuous (jump ∘ jump) := by
  intro h
  have agree : Set.EqOn (jump ∘ jump) id (Set.Iio 0) := by
    intro t ht
    simp [Function.comp_apply, jump, Set.mem_Iio.mp ht]
  have hclosed := agree.closure h continuous_id
  have hz : (0 : ℝ) ∈ closure (Set.Iio 0) := by simp [closure_Iio]
  have contra : jump (jump 0) = 0 := hclosed hz
  norm_num [jump] at contra

end HemiSquare

open HemiSquare in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25316.main) := by
  intro hall
  let e : H := lp.single 2 (0 : ℕ) 1
  let i (t : ℝ) : H := t • e
  let p : H →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 0
  have pi' (t : ℝ) : p (i t) = t := by
    change (t • e) 0 = t
    simp [e]
  let U (x : H) := i (jump (p x))
  obtain ⟨V,hV,h⟩ := hall H infinite_dim U
  have hu (x : H) : V (V x) = i (jump (jump (p x))) := by
    simpa only [Function.comp_apply, U, pi'] using (congrFun h x).symm
  let v (t : ℝ) := p (V (i t))
  have hv (t : ℝ) : V (i t) = i (v t) := by
    obtain ⟨s, hs⟩ := (jump_onto.comp jump_onto) t
    change jump (jump s) = t at hs
    have hi : V (V (i s)) = i t := by rw [hu,pi',hs]
    have hw : V (i t) = i (jump (jump (p (V (i s))))) := by rw [← hi,hu (V (i s))]
    unfold v
    rw [hw,pi']
  have heval : Continuous (fun x : WeakSpace ℝ H => p ((toWeakSpace ℝ H).symm x)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ H).flip p
  have hcont : Continuous v := by
    simpa only [v,i, Function.comp_def,zero_add,LinearEquiv.symm_apply_apply] using
      heval.comp (hV 0 e)
  apply square_jump
  have heq : v ∘ v = jump ∘ jump := by
    funext t
    change p (V (i (v t))) = jump (jump t)
    rw [← hv, hu, pi', pi']
  exact heq ▸ hcont.comp hcont
