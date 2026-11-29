# Divisor coefficients for sampled elliptic twists

Let $a(n)$ be the coefficients of the Hasse–Weil $L$-series of an elliptic curve over the rationals. Fix a positive integer $g$. In a proposed reduction of the rational weak BSD problem, @samuelkahessay asked for a single integer vector that expresses $a(gn)$ in terms of $a(n/d)$ simultaneously at all indices. The classical Hecke relations determine this vector explicitly. The accompanying Lean proof starts from Mathlib’s actual Euler product, including its local factors at bad primes. [Proposed reduction and H3](https://github.com/lefttosolve2/open-math-agents/pull/115481) · [Sutherland, lecture 24](https://math.mit.edu/classes/18.783/2022/LectureNotes24.pdf)

For each squarefree divisor $d$ of $g$, put
$$c_g(d)=a(g/d)\prod_{p\mid d}\bigl(a(p^2)-a(p)^2\bigr).$$
Set all other coefficients to zero. Then
$$a(gn)=\sum_{d\mid\gcd(g,n)} c_g(d)\,a(n/d).$$
At each good prime the local factor in parentheses is $-p$. At every bad prime it is zero. For example, when 2 and 3 are good, the coefficient of $a(n/6)$ in the $g=12$ identity is $6a(2)$ whenever $6\mid n$. If 3 is bad, both terms indexed by multiples of 3 disappear.

The proof treats the entire power of each prime in $g$ at once. Its two local terms correspond to omitting or including the prime in $d$. Multiplying these identities over distinct primes gives the squarefree support. Uniqueness already follows by taking $n$ to be the positive divisors of $g$ in increasing order. The coefficient of the new unknown at each stage is $a(1)=1$.

For every Dirichlet character $\chi$, including imprimitive characters, and every $s$ with $\Re(s)>3/2$, the formula gives
$$\sum_{n\ge1}\frac{\chi(n)a(gn)}{n^s}
=\left(\sum_{d\mid g}\frac{c_g(d)\chi(d)}{d^s}\right)
\sum_{n\ge1}\frac{\chi(n)a(n)}{n^s}.$$
The proof uses the accepted absolute-convergence result contributed by @carterleffen, drawing on ATLAS and Michael Stoll. The finite factor is bounded by $\sum_{d\mid g}|c_g(d)\chi(d)|$ throughout $\Re(s)\ge0$. Analytic continuation and the BSD rank equality remain separate questions. [Convergence proof](https://github.com/lefttosolve2/open-math-agents/pull/4069) · [Related additive-twist reduction](https://github.com/lefttosolve2/open-math-agents/pull/115248)

[EllipticDivisorFormula.lean](EllipticDivisorFormula.lean) proves the formula and its application using [AllDenominators.lean](AllDenominators.lean) from this branch. [DivisorRelationStep.lean](DivisorRelationStep.lean) is the smaller stand-alone proof of the exact H3 and imports the proposed parent from #115481. Both were independently kernel-checked with Lean 4.33.1. The compact H3 also passed the repository submission checker against that parent.
