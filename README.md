# A counterexample to Boyd's large-parameter floor recurrence

Boyd's 1993 proposal gives a rational generating function for the floor sequence starting at $a,a^2-a+1$ for every integer $a\ge2849$. The predicted terms agree through index 17, then exceed the true term by one at index 18, for **every** $a\ge9$. The same denominator cannot govern even an eventual recurrence for this orbit when $a\ge7$. [Original chapter, p. 338](https://doi.org/10.1093/oso/9780198536680.003.0025) · [Annotated chapter, p. 7](https://www.researchgate.net/publication/262181133_Linear_recurrence_relations_for_some_generalized_Pisot_sequences_-_annotated_with_corrections_and_additions)

- [Proof, exact counterexample and eventual-recurrence obstruction](large-parameter.md)
- [A necessary count of the even exponents in any formula of this form](corrections.md)
- [Formal uniform theorem in the ring of power series](Unsolved/Direct/BoydSeriesUniform.lean)
- [Independent internal review](audit/review.md)

Run `python3 check_prefix.py` for the precise first discrepancy by integer polynomial arithmetic. Run `lake build` for the Lean development at the pinned Mathlib revision. The formal theorem proves that the printed series fails for each $a\ge9$. The exact first error and the impossibility of every later onset are proved in the note.

## Boyd's separate 2016 conjecture for T(6,31)

This later formula uses different exponents. The published lower bound on the starting index beyond which the candidate always obeys the floor update improves from 500 billion to 69 billion. The outstanding interval runs from 20,000,000 to 68,999,999,999 inclusive. [Proof](a6/saddle.md) · [Independent check](a6/review.md) · [Previous tail proof](https://github.com/Mapika/open-math-agents/blob/ab786af7288f452a894b431fa89e759f0bcad75e/research/boyd-floor-tail/phase.md) · [Order dichotomy](https://github.com/Mapika/open-math-agents/blob/9a576d0102d683134348edd614f04aa4a66fb7b4/research/boyd-eventual-order/gap.md) · [2016 conjecture](https://oeis.org/A275904)

To reproduce the interval inequalities, run `python3 a6/certificate.py` and `python3 a6/edge_check.py` with python-flint installed.
