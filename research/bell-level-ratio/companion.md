# The neighboring decimal on A139383

The entry for [A139383](https://github.com/oeis/oeisdata/blob/main/seq/A139/A139383.seq) proposes a positive leading constant with digits $2.86539\ldots$. The adjacent-height limit gives exactly $c/e$, where the certified A261280 constant satisfies $7.7889863<c<7.7889865$. Rational upper and lower bounds for $e$, using the same Taylor bounds as the [certificate](certificate.md), give
$$
2.8654079<c/e<2.8654081.
$$
Thus the sequence has the conjectured shape with a positive constant, and the proposed decimal prefix on A139383 requires correction. The [registration of A139383](https://github.com/lefttosolve2/open-math-agents/pull/69187) concerns the ratio alone. The [A261280 registration](https://github.com/lefttosolve2/open-math-agents/pull/76084) includes the interval $[7.7889,7.789)$, which the certificate verifies. [Rational comparison](companion.py)
