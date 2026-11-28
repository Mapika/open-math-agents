# The first failing layer of the generalized-snake root disk

For a word of length $m$ in L and R, excluding the initial empty symbol, take the closed disk centered at $-(m+4)/2$ with radius $(m+2)/2$. This is the disk with diameter given by the two extreme forced Ehrhart roots in Theorem 2.9 of Lee, Vindas-Meléndez and Wang. [Primary source, Theorems 2.9 and 4.14 and Conjecture 5.1(2)](https://doi.org/10.1016/j.disc.2026.115072)

**Theorem.** Every generalized snake of length $m$ satisfies the corrected disk bound if and only if $0\le m\le8$. At length nine, precisely two of the 512 words violate it: the two alternating words, related by interchanging L and R. At every length thereafter an alternating word violates it.

The universal conclusion uses the [exact alternating-word threshold](regular_snake_disk_threshold.md) at lengths nine and above. The short lengths and the uniqueness statement at length nine are finite, exact calculations. Zeng's withdrawn manuscript reported the individual regular-snake counterexamples at lengths nine and ten. The original paper reported a numerical check through length nine. [Withdrawn report](https://doi.org/10.2139/ssrn.7407318)

## Exact finite verification

Put $n=m+1$. The numerator $h_w(z)$ of the Ehrhart series has degree $n$. For a constant word it has coefficients $\binom{n+1}{i}\binom{n+1}{i+1}/(n+1)$, including the empty-word base $h_\epsilon=1+z$. For a nonconstant word write $w=A b^s$ with $s$ the length of its last run, and let $A'$ delete the last letter of $A$. Theorem 4.14 of the source gives
$$
h_w=h_{A'}h_{b^s}+h_Ah_{b^{s-1}}-(1+z)h_{A'}h_{b^{s-1}}.
$$
The exact checker computes all these polynomials by integer arithmetic.

For the centered, radius-scaled variable $x=(2t+n+3)/(n+1)$, the known roots can be divided out of each term in the order-series binomial expansion. Up to a positive constant the residual polynomial equals
$$
\sum_{i=0}^n [z^i]h_w(z)
\prod_{j\in J_i}\big((n+1)x+2j-n-3\big),
\qquad
J_i=\{1-i,\ldots,0\}\cup\{n+3,\ldots,2n+2-i\}.
$$
This is the same factor cancellation as in the alternating-threshold proof; the derivation only uses the numerator coefficients and the dimension $2n+2$, so it applies to every word.

The checker uses the exact Schur reduction proved in the threshold manuscript. In integer arithmetic it compares the absolute first and last coefficient, reduces while the leading coefficient is larger, and stops with an exterior-root verdict if the last coefficient is larger. Equality would terminate the checker as undecided. No equality occurred for any of the 1,023 words. At lengths zero through eight all 511 words reduced to a nonzero constant. At length nine, 510 reduced to a nonzero constant; the two outside-root verdicts were precisely LRLRLRLRL and RLRLRLRLR. The forced roots lie in the closed disk at every length, completing the proof. [Python verifier](generalized_snake_disk_layers.py)
