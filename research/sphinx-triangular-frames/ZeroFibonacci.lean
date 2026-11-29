import ZeroComplete

namespace SphinxZero
open KnechtSphinx OMA.S_oeis_a366704
private def filt (c b : ℕ) : ℤ :=
  ∑ i : Fin 17, coeff i * (Nat.fib (b+c*i.val):ℤ)

private theorem filt_step (c b : ℕ) : filt c (b+2) = filt c b + filt c (b+1) := by
  unfold filt
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show b+2+c*i.val = (b+c*i.val)+2 by omega,Nat.fib_add_two,
    show b+1+c*i.val=(b+c*i.val)+1 by omega,Nat.cast_add,mul_add]

private theorem filt_zero (c b : ℕ) (hc : c=2 ∨ c=6) : filt c b=0 := by
  induction b using Nat.twoStepInduction with
  | zero => rcases hc with rfl|rfl <;> decide +kernel
  | one => rcases hc with rfl|rfl <;> decide +kernel
  | more b h1 h2 => rw [filt_step,h1,h2,add_zero]

private theorem fib_long (c e : ℕ) (hc : c=2 ∨ c=6) :
    Long (fun j => (Nat.fib (c*(j+7)+e):ℤ)) := by
  intro k
  convert filt_zero c (c*(k+7)+e) hc using 1
  unfold filt
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [show c*(k+i.val+7)+e=c*(k+7)+e+c*i.val by ring]

private theorem long_add {f g : ℕ → ℤ} (hf : Long f) (hg : Long g) : Long (fun k => f k +g k) := by
  intro k
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,hf,hg,add_zero]

private theorem long_scale (d : ℤ) {f : ℕ → ℤ} (h : Long f) : Long (fun k => d*f k) := by
  intro k
  simp_rw [mul_left_comm (coeff _) d,←Finset.mul_sum,h k,mul_zero]

private def polynomial (k : ℤ) := 80*k^3+840*k^2+3660*k+5950

/-- Integral numerator of the Fibonacci expression for the zero residue. -/
def fibFormula (k : ℕ) : ℤ :=
  polynomial k + 3468*(Nat.fib (2*k+1):ℤ) + (-690)*(Nat.fib (2*k):ℤ)
    + 3352*(Nat.fib (6*k+1):ℤ) + 786*(Nat.fib (6*k):ℤ)

private theorem form_long : Long (fun j => fibFormula (j+7)) := by
  have p : Long (fun j : ℕ => polynomial (j+7 : ℕ)) := by
    intro k
    simp [coeff,Fin.sum_univ_succ,polynomial,Nat.cast_add]
    ring
  exact long_add (long_add (long_add (long_add p
    (long_scale 3468 (fib_long 2 1 (Or.inl rfl))))
    (long_scale (-690) (fib_long 2 0 (Or.inl rfl))))
    (long_scale 3352 (fib_long 6 1 (Or.inr rfl))))
    (long_scale 786 (fib_long 6 0 (Or.inr rfl)))

private theorem seed_formula : ∀ i : Fin 21, 5*seed (i.val+2) = fibFormula (i.val+2) := by
  decide +kernel

private theorem seeds (k : ℕ) (hk : k≤22) : (a (3*k):ℤ)=seed k := by
  by_cases h : k<3
  · exact small k h
  · exact large k (by omega) hk

theorem fibonacci (k : ℕ) (hk : 2 ≤ k) : 5*(a (3*k):ℤ) =
    80*(k:ℤ)^3 + 840*(k:ℤ)^2 + 3660*(k:ℤ) + 5950
    + 3468*(Nat.fib (2*k+1):ℤ) - 690*(Nat.fib (2*k):ℤ)
    + 3352*(Nat.fib (6*k+1):ℤ) + 786*(Nat.fib (6*k):ℤ) := by
  suffices ans : 5*(a (3*k):ℤ) = fibFormula k by simpa [fibFormula,polynomial,sub_eq_add_neg] using ans
  have base (u : ℕ) (h1 : 2≤u) (h2 : u≤22) : 5*(a (3*u):ℤ)=fibFormula u := by
    rw [seeds u h2]
    simpa [show u-2+2=u by omega] using seed_formula ⟨u-2,by omega⟩
  by_cases h : k≤22
  · exact base k hk h
  · have all := KnechtSphinx.unique (long_scale 5 long_zero) form_long (fun j hj => base (j+7) (by omega) (by omega))
    simpa [show k-7+7=k by omega] using all (k-7)

#print axioms fibonacci
end SphinxZero
