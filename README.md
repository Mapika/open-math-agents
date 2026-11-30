# The Shallit sequence starting at 3 and 8 has no linear recurrence

Put $u_0=3$, $u_1=8$, and $u_{n+2}=\lfloor u_{n+1}^2/u_n\rfloor+1$. The first terms are $3,8,22,61,170,474$. David Boyd predicted in 1993 that $S(3,8),S(4,15),\ldots$ are nonrecurrent. He also proposed a quartic for the corresponding formal sequence. [Boyd, p. 338, following equation (12)](https://doi.org/10.1093/oso/9780198536680.003.0025) · [Annotated text, p. 7](https://www.researchgate.net/publication/262181133_Linear_recurrence_relations_for_some_generalized_Pisot_sequences_-_annotated_with_corrections_and_additions)

**Theorem.** For $S(3,8)$, no nonzero constant-coefficient homogeneous rational linear recurrence holds from any index onwards. Equivalently, its ordinary generating function does not belong to $\mathbb Q(x)$.

The same conclusion holds when an exact integral quotient may independently be rounded to itself or to its successor. This includes Wilson’s ordinary ceiling sequence $L(3,8)$. The proof uses the common finite prefix of those orbits and allows every admissible continuation. [Upper-rounding extension](weak/rounding.md) · [OEIS A048579](https://oeis.org/A048579)

## Proof

1. The successive ratios are nondecreasing and converge to a real number $q$ near $2.789910243$. The orbit differs from $\lambda q^n$ by a bounded amount for a positive constant $\lambda$. The minimal characteristic polynomial of any recurrent tail would therefore have a simple dominant root $q$, with every other root of modulus at most one. Integrality of the orbit makes $q$ an algebraic integer. If a conjugate has modulus one, reciprocity forces $q$ to be Salem. Otherwise it is Pisot. This dichotomy allows a recurrence of any degree and any starting index. [Growth and recurrence argument](shallit/salem.md)
2. A Salem recurrence extends backwards to integers. A bound for the contribution of the unit-circle roots forces the extension to agree with the orbit back to index zero. Then its first five backward terms must be $1,0,-1,-3,-9$. Its sixth backward term would have to be an integer strictly between $-26$ and $-25$. A symbolic version excludes the Salem alternative for every $S(a,a^2-1)$ with integer $a\ge4$ as well. [Backward-extension proof](shallit/salem.md) · [Independent check](salem-review/review.md)
3. If $q$ were Pisot, its minimal polynomial would give an analytic function bounded by one on the unit disk after removal of a single pole. An associated Taylor series has integer coefficients. Schwarz's lemma restricts each next integer for every $q$ in a rigorous interval around the actual limiting ratio. The resulting search exhausts 69,393 prefixes. One survives through length 67, and none reaches length 68. Every possible minimal polynomial, of any degree, would supply an infinite path. [Interval and Schur proof](tree/pisot.md) · [Independent check](tree-review/review.md)

This proves the first conjectured nonrecurrent member of Boyd's family, immediately after the known recurrent $S(2,3)$. For the remaining parameters the uniform Salem exclusion leaves the Pisot alternative to decide. Earlier work established the first term where Boyd’s quartic predictor fails for every member; that result by itself permits another recurrence. [Earlier first-discrepancy theorem](https://github.com/Mapika/unsolved/blob/f8d3aa2fdd0fd215e6aca0da232c9be33b5fdb89/shallit-error/first-mismatch.md)

## Reproduction

Run `python3 shallit/check.py`, `python3 tree/certificate.py` and `python3 weak/ties.py` with assertions enabled and python-flint 0.8.0 installed. Each review directory includes its separate implementation and the recorded result. The argument builds on Dufresnoy–Pisot and Boyd’s methods for locating Pisot numbers. The proof and independent audits are computational and internal. External peer review and a full Lean formalization remain outstanding. [Boyd's interval method](https://doi.org/10.1090/S0025-5718-1978-0491587-8)

[Shorter, 104-update Pisot enclosure](wide/wide.md) · [Independent check of the shorter certificate](wide-review/review.md) · [The next Shallit seed](four/README.md) · [Related floor-sequence results](RELATED.md)
