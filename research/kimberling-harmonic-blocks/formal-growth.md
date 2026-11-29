# Formal growth estimates for A225920, A225921 and A225922

Write $a(1),a(2),\ldots$ for one of the three registered sequences and $c$ for its shift. For each sequence Lean proves that there are real numbers $L>2$ and $C>0$ such that

$$
|a(n+1)+c-CL^n|\leq 2\qquad(n\geq 0).
$$

The same $L$ is the limit of the original consecutive-term ratios. For each pair of shifted endpoints $u=a(n+1)+c$ and $v=a(n+2)+c$ the proof gives $(v+1)/(u+1)\leq L\leq(v+2)/u$. At $n=500$ this certifies an interval of width $2^{-700}$ for each of the three limits. Each module exposes the integer numerator of its lower endpoint as a decimal numeral.

The kernel checks each initial comparison with exact rationals. For longer blocks it proves a centered logarithmic estimate and uses two integer comparisons to check that the proposed endpoint passes the strict test and its predecessor fails. The quadratic estimate proposes a candidate. The two comparisons certify it. The middle registration supplies its initial pair $(1,14)$ directly.

An additional theorem shows that each registered recurrence conjecture would force its actual ratio limit to be a Pisot or Salem number. It covers arbitrary rational coefficients and uses the starting index from the corresponding registration. In the Salem case it proves that the reciprocal of the growth factor is a conjugate and every conjugate other than this reciprocal and the growth factor itself has modulus one. The written proof in this directory excludes both alternatives. The formal supplements here reach the alternatives and enclose the three numbers.

## Replaying the formal results

Use the registration environment (Lean 4.33.1) and its original statement modules OMAStatements.S_oeis_a225920, OMAStatements.S_oeis_a225921 and OMAStatements.S_oeis_a225922. Compile the following files in order with this directory on LEAN_PATH. Run `lean -o Module.olean Module.lean` and `leanchecker Module` for each module.

1. HarmonicBounds, ChainGrowth, ShiftedMass, RegisteredChains, ExponentialGrowth, RegisteredGrowth.
2. CenteredBlocks, EndpointSigns, EndpointReplay, IntervalFive, IntervalSix, IntervalSeven.
3. HarmonicSpectrum, Reciprocal, CanonicalDichotomy for the modular proof of the alternatives.

The standalone file [RegisteredDichotomy.lean](standalone/RegisteredDichotomy.lean) includes its own dependencies and can be compiled in a separate directory with the same three registered statements available. The final declarations use only propositional extensionality, classical choice and quotient soundness.

Kimberling already described the convergence phenomenon for related initial pairs, and Alekseyev reported tests below order 50. The centered harmonic estimate has classical precedents in DeTemple and Wang. Boyd's treatment of Pisot sequences motivates the spectral and backward arguments. [Kimberling's earlier table](https://oeis.org/A224820) · [Sequence family](https://oeis.org/A225918) · [Boyd's paper](https://www.numdam.org/item/AST_1979__61__35_0.pdf).
