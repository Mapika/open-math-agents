# The exact maximum for cyclic arithmetic-progression arrangements

Let $a(n)$ be the maximum number of distinct integers from $1,\ldots,n$ that can be placed around a circle so that any three neighbors form an arithmetic progression after reordering. Put $a(0)=a(1)=a(2)=0$. The answer for every $n$ is
$$
a(n)=3\lfloor n/3\rfloor-3\,\mathbf 1_{\{7,8\}\,\cup\,\{6,12,\ldots,234\}}(n).
$$
In particular, **240 is the first multiple of six admitting a full circle**. Barker's proposed recurrence fails exactly at $n=240$ and $n=241$ in its stated range $n>15$. It holds at every later index.

Cariboni supplied the early cycles and reported exclusions through 114. DavidAGRG's earlier work supplied the full cycle on 240 labels and reported a CP-SAT search through 234. Our [six-label extension](cycles.md) proves that the positive cases continue indefinitely. Here the finite negative cases have independently replayable unsatisfiability proofs, and we combine them with the infinite construction to determine every term. [Cariboni and Barker](https://oeis.org/A334625) · [Related full-cycle question](https://oeis.org/A336351) · [DavidAGRG's original disproof](https://github.com/lefttosolve2/open-math-agents/pull/77690)

## Finite exclusions

Orient a proposed full circle and write $d_i=x_{i+1}-x_i$, taking indices cyclically. The three possibilities for the midpoint of an arithmetic progression imply $d_{i+1}\in\{d_i,-2d_i,-d_i/2\}$. Thus the nonzero absolute differences have a common odd part. It divides every difference of two labels, by following the circle. As both 1 and 2 occur, the odd part is 1. All the signed differences also have the same residue modulo 3, since $-2\equiv1\pmod3$. This residue is nonzero, so reversing the circle if necessary makes every difference 1 modulo 3.

Give one Boolean variable to each directed arc $x\to y$ on $[1,n]$ with $|y-x|$ a power of two and $y-x\equiv1\pmod3$. A full circle uses exactly one arc in and one out of each vertex. Two consecutive arcs forcing an invalid triple cannot both be used. Every nonempty proper subset has a selected outgoing arc. For each of the 39 multiples of six through 234, a finite list of such constraints is inconsistent. The [replay bundle](finite/README.md) regenerates each exact CNF and its LRAT proof, then checks the proof independently. Failure to find a satisfying assignment alone is insufficient; the checker must derive the empty clause.

There is also a [separate audit of the mathematical meaning of individual clauses](finite/clause_audit.cpp). It reconstructs arc labels by scanning all ordered vertex pairs. For each positive clause it deletes exactly those arcs and verifies that the remaining directed graph is no longer strongly connected. Every Hamiltonian circle must therefore select at least one of them. For each negative binary clause it verifies a degree conflict or an arithmetic-progression conflict directly. This test does not use the cuts chosen by the solver.

## From nonexistence to exact values

All allowed circle lengths are multiples of three, including circles on proper subsets. The [previous proof](cycles.md) gives the upper bound $3\lfloor n/3\rfloor$, full circles on $9+6j$ and $240+6j$ labels, and circles of size $12+6j$ in $[1,13+6j]$. For $12\le n\le234$ divisible by six, use the full circle on $n-3$ labels. The finite exclusion rules out size $n$, leaving $n-3$ as the maximum.

For $3\le n\le8$, the circle $(1,2,3)$ gives the lower bound. Exhaustive enumeration on $[1,8]$ rules out **every six-label subset**: build lists one label at a time, forbidding duplicates and requiring every available triple to form an AP, then check both wraparound triples. This is a separate Lean kernel calculation. A full-circle exclusion on $[1,6]$ alone would leave the cases $n=7,8$ undetermined. For $n<3$ the upper bound is zero. This proves the displayed answer.

## Corrected generating function

Let $A(x)=\sum_{n\ge0}a(n)x^n$. Compared with $3\lfloor n/3\rfloor$, subtract three at $7,8$ and at $6,12,\ldots,234$. Summing the finite geometric progression gives
$$
(1-x)(1-x^6)A(x)
 =3x^3(1+x^6+x^{10}-x^{12})+3x^{240}(1-x).
$$
The correction to Barker's proposed generating function itself is $3x^{240}/(1-x^6)$. The coefficients of $(1-x)(1-x^6)A(x)$ above degree 15 vanish except for $+3$ at 240 and $-3$ at 241. This proves the assertion about the recurrence.

[ExactValues.lean](ExactValues.lean) proves the small cases unconditionally and derives all values and failure indices from the 39 finite exclusions. [ExactSeries.lean](ExactSeries.lean) proves the formal power-series identity from the same explicit premise. The LRAT replay discharges that premise outside Lean; the [infinite construction](CyclicArrangements.lean) is kernel-checked independently of the SAT solver.
