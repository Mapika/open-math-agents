# Rational additive twists and primitive multiplicative twists

For a rational elliptic curve, the completed additive twists at **every rational parameter in [0,1)** have the continuation required by LeftToSolve’s normalized analytic step if and only if the completed multiplicative twists by **every primitive Dirichlet character** have that continuation. Both sides require an entire function, bounded on the whole closed strip $0\leq\Re(s)\leq2$, which agrees with $(2\pi)^{-s}\Gamma(s)$ times the original Dirichlet series on $\Re(s)>3/2$. The bound may depend on the curve and the twist. The Lean theorem refers directly to the registered additive statement. [Registered theorem](RegisteredEquivalence.lean) · [Formal proof](AllDenominators.lean) · [Original analytic step](https://github.com/lefttosolve2/open-math-agents/pull/34518)

## From additive to multiplicative

At a positive modulus $q$, ordinary finite Fourier inversion expands every complex residue weight in the $q$ additive characters $n\mapsto \exp(2\pi i jn/q)$, with $0\leq j<q$. Their phases have norm one. Absolute convergence of the original series therefore justifies the finite linear combination in the right half-plane. The same combination of the entire continuations supplies a uniform strip bound by the triangle inequality. Choosing the weight of a primitive character proves this direction, including the trivial character of conductor one.

## From primitive to additive

Write $f(n)$ for the registered elliptic coefficients. Extracting coefficients of Mathlib's actual Euler product gives, for each prime $p$, constants $A_p,C_p$ such that
$$f(pm)=A_p f(m)-C_p\,\mathbf1_{p\mid m}\,f(m/p).$$
The good-reduction local denominator is quadratic. At a bad prime the quadratic coefficient vanishes, with constant local denominator at additive reduction. This step uses the actual local factors and applies to every prime of the curve.

For a positive integer $d$ and character $\chi$, consider the sequence $\chi(n)f(dn)$. Induct on $d$ by writing $d=pe$. When $p\mid e$, the recurrence uses the two smaller dilations $e$ and $e/p$. When $p\nmid e$, its correction is supported at indices $n=pk$. On those indices $\chi(n)=\chi(p)\chi(k)$, even when $p$ divides the modulus. Extending a sequence supported at all $k$ to one supported only at $pk$ introduces the Dirichlet factor $p^{-s}$. Its norm is at most one throughout the closed strip. This proves continuation for sampled coefficients from continuation for the original character twist.

To pass from a primitive character to its induced character at a multiple of the conductor, adjoin the extra primes one at a time. Adjoining $p$ zeros precisely the coefficients at multiples of $p$ that survived the previous level. The deleted part is the sampled sequence $\chi(p)\chi(k)f(pk)$ supported at $n=pk$, whose continuation was just proved. The argument also covers repeated primes and conductors sharing primes with the curve.

Finally partition the indices by $d=\gcd(n,q)$. On that stratum $n=dk$ with $k$ a unit modulo $q/d$. Finite character orthogonality on those units expands the restriction of any residue weight. Putting the strata back together produces the requested additive twist, including the zero residue via $d=q$. The same argument works for arbitrary periodic coefficient weights.

## Sources and reproduction

The stand-alone Lean source uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The original absolute-convergence proof was contributed by **@carterleffen**, building on ATLAS and Michael Stoll; the source retains its credits and licensing. The Fourier identities are classical. Nordentoft discusses the Birch–Stevens formulas for nonprimitive characters and Sutherland gives the good- and bad-prime coefficient recurrences. [Absolute-convergence PR](https://github.com/lefttosolve2/open-math-agents/pull/4069) · [Nordentoft](https://noter.math.ku.dk/phd20an.pdf) · [Sutherland](https://math.mit.edu/classes/18.783/2022/LectureNotes24.pdf)

From a pinned project containing Mathlib, run `lake env lean -o AllDenominators.olean AllDenominators.lean`. To replay the explicit registry wrapper, also build the merged #34518 parent module and include its build directory and the newly compiled AllDenominators module on Lean’s search path. The theorem names are `RationalTwists.elliptic_twist_iff` and `RationalTwists.registered_primitive_iff`.

The [submitted reduction](https://github.com/lefttosolve2/open-math-agents/pull/115248) separates the local recurrence from the multiplicative analytic input. A [single-file proof of its first step](EulerRecurrenceStep.lean) passed the pinned checker against that reduction. The reduction must merge before the official step can be submitted.

The equivalence is a formalization of a classical analytic route. Establishing either continuation family unconditionally in Lean still requires an analytic input such as modularity. The general Birch and Swinnerton-Dyer rank equality remains open.
