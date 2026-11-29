# The finite checks for Kimberling’s three harmonic sequences

Each file below imports its own original LeftToSolve statement. It proves that one explicit Boolean equation implies the negation of that statement. The equation asks whether a finite tree of possible integer coefficients is exhausted in a closed interval containing the actual growth rate.

| Sequence | Shift | Tree depth | Source |
| --- | ---: | ---: | --- |
| A225920 | 5 | 61 | [SingleFive.lean](SingleFive.lean) |
| A225921 | 6 | 53 | [SingleSix.lean](SingleSix.lean) |
| A225922 | 7 | 56 | [SingleSeven.lean](SingleSeven.lean) |

A hypothetical recurrence first gives a Pisot growth rate by the [Salem exclusion](salem-exclusion.md). Dufresnoy, Pisot and Boyd's classical method associates a bounded analytic function and an integer power series to its minimal polynomial. The denominator has a zero at the inverse growth rate. The proof cancels that factor before applying the maximum principle on the closed disk. It then shows by induction that the power series would produce a permitted path at every finite depth. The interval calculation bounds the entire closed window and treats an unresolved boundary coefficient as a failure to certify exclusion.

Independent internal reviewers recompiled all three files against their literal registrations and checked their conditional conclusions with separate kernel runs. In particular the independently written guards use the original interval numerators and positive reciprocal bounds, and match each source to its own depth. The factorizations of the large powers in these files preserve the integer scales and real interval endpoints.

The executable finite searches returned true in all three cases. The three linked theorems still take those equalities as hypotheses. They contain the analytic and interval arithmetic proofs used by the [written disproof](README.md) and can be checked separately from a kernel replay of the numerical equalities.
