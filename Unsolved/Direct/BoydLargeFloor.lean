import Mathlib

/-!
STATUS: NEW

David W. Boyd, “Linear recurrence relations for some generalized Pisot sequences,”
*Advances in Number Theory* (1993), pp. 333–340, p. 338. In the annotated
version, p. 7, Boyd gives `F = a + x - x² - x⁴ - x²²` and writes that
“this seems to be the correct recurrence for T(a, a²−a+1) for such a.”
The stated range is `a ≥ 2849`. Source and author-annotated version:
https://doi.org/10.1093/oso/9780198536680.003.0025
https://www.researchgate.net/publication/262181133

We define the true floor orbit independently and check the coefficient of
`(1 + x - xF) T - F` at degree 18. The computation arose from testing the
printed denominator after comparing its positive and negative real poles.
A search of the annotated chapter, OEIS A275904, Ekhad–Sloane–Zeilberger,
preprints, archive and software records, and public proof submissions located
no prior correction of this particular formula. This does not decide the
existence of another recurrence or Boyd's separate 2016 proposal for `a = 6`.
-/

namespace BoydLargeFloor

/-- The two successive terms of Boyd's floor orbit with the stated seeds. -/
def window (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a, a ^ 2 - a + 1)
  | n + 1 => let (u, v) := window a n; (v, v ^ 2 / u)

/-- Coefficient of `x^k T(x)` at degree `n`, extended by zero before `k`. -/
def shift (a n k : ℕ) : ℤ :=
  if k ≤ n then ((window a (n - k)).1 : ℤ) else 0

/-- Conjectured numerator coefficient. -/
def numerator (a n : ℕ) : ℤ :=
  match n with
  | 0 => a
  | 1 => 1
  | 2 | 4 | 22 => -1
  | _ => 0

/-- Coefficient of `(1 + x - x F) T - F`, expanded by multiplying the two series. -/
def residual (a n : ℕ) : ℤ :=
  shift a n 0 + (1 - (a : ℤ)) * shift a n 1 - shift a n 2 +
    shift a n 3 + shift a n 5 + shift a n 23 - numerator a n

/-- With denominator of constant term 1 the proposed rational generating function
is equivalent to this coefficient identity at every nonnegative index. -/
def conjecture : Prop := ∀ a : ℕ, 2849 ≤ a → ∀ n : ℕ, residual a n = 0

-- The small example T(4,13) is identified in Boyd's paper and OEIS A010919.
example : (List.range 10).map (fun n => (window 4 n).1) =
  [4, 13, 42, 135, 433, 1388, 4449, 14260, 45706, 146496] := by decide

/-- A parameter strictly inside the proposed range already fails at degree 18. -/
theorem counterexample : residual 2850 18 = -1 := by decide

theorem boyd_large_floor_false : ¬conjecture := by
  intro h
  have hz := h 2850 (by decide) 18
  rw [counterexample] at hz
  contradiction

#print axioms boyd_large_floor_false

end BoydLargeFloor
