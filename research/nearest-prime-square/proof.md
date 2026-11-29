# Rounding prime cubes to prime squares agrees for almost every prime base

For a positive integer $n$, compare two choices. One selects the prime nearest to $n^{3/2}$. The other selects the prime whose square is nearest to $n^3$. Call $n$ exceptional if either choice has a tie or if the choices differ.

**Theorem.** The number of exceptional integers $n\le X$ is $O(X^{5/6})$. In particular, among the prime bases up to $X$, the proportion of exceptions is $O(X^{-1/6}\log X)$.

This gives a power-saving exceptional set for the July 2026 prime-base conjecture in OEIS A397790 and A397789. Jianing Song proved uniqueness of the closest prime square for prime bases and explicitly identified the strict midpoint inequality for a disagreement in both entries on July 14, 2026. We start from his criterion and count the bases that can satisfy it or lie at an endpoint. The estimate below covers both ties and disagreements even for composite bases. Whether there is any prime-base disagreement remains open. [A397790](https://oeis.org/A397790) · [A397789](https://oeis.org/A397789)

## The interval in a prime gap where the choices can differ

Work in $X\le n<2X$, with $X$ large. Write $z=n^{3/2}$, $Y=X^{3/2}$. If $z$ itself is prime, both choices select it uniquely. Otherwise let $p<r$ be the consecutive primes bracketing $z$. Monotonicity shows that both minimizers must come from this pair. Put $m=(p+r)/2$, $d=(r-p)/2$. For large $X$, both primes are odd, so $m$ is an integer. Nearest-prime rounding switches at $m$, and nearest-square rounding switches at $\sqrt{(p^2+r^2)/2}=\sqrt{m^2+d^2}$. Thus every exception satisfies
$$
m\le z\le\sqrt{m^2+d^2},\qquad
0\le z-m\le\frac{d^2}{2m}.
$$
The endpoints include both possible ties. All gaps considered have endpoints comparable to $Y$, by Bertrand's postulate.

## Counting large gaps

By Baker, Harman and Pintz, $r-p\ll Y^{0.525}$. Consequently the exceptional interval belonging to any one gap has length $O(Y^{0.05})=O(X^{0.075})$. Consecutive values of $n^{3/2}$ on the dyadic interval are separated by at least $3\sqrt X/2$, so a gap can account for at most one exception. The bracketing gaps have disjoint interiors in an interval of length $O(Y)$. The number with $r-p>X^{2/3}$ is therefore $O(Y/X^{2/3})=O(X^{5/6})$. [Baker–Harman–Pintz, *The Difference Between Consecutive Primes, II*](https://doi.org/10.1112/plms/83.3.532)

## Counting small gaps

If $r-p\le X^{2/3}$, an exception requires $n^{3/2}$ to lie within $C X^{-1/6}$ of an integer. To bound the number of such $n$, put $e(t)=\exp(2\pi i t)$ and $H=\lfloor X^{1/6}\rfloor$. For $1\le h\le H$ the second derivative of $ht^{3/2}$ has size comparable to $hX^{-1/2}$ on $[X,2X]$. Van der Corput's second derivative estimate gives
$$
\left|\sum_{X\le n<2X}e(hn^{3/2})\right|
\ll X^{3/4}h^{1/2}+X^{1/4}h^{-1/2}.
$$
By the Erdős–Turán inequality, the number within distance $CX^{-1/6}$ of an integer is at most a constant times
$$
X^{5/6}+X/H+
\sum_{h=1}^H\frac{X^{3/4}h^{1/2}+X^{1/4}h^{-1/2}}h
\ll X^{5/6}.
$$
One may count a slightly larger arc to include both endpoints. Combining the two cases and summing the dyadic bounds proves the assertion for all integers. Division by the prime number theorem gives the stated prime proportion. [Second derivative estimate](https://perso.univ-st-etienne.fr/rool6510/robert-2015-indag.pdf) · [Erdős–Turán, *On a problem in the theory of uniform distribution. I*](https://users.renyi.hu/~p_erdos/1948-02.pdf)

## A finite check

The accompanying standard-library program tests all integer bases from 2 through 50,000. It brackets each integer square root with an exact sieve and uses the signs of $4n^3-(p+r)^2$ and $2n^3-p^2-r^2$. It finds 28 nearest-prime ties, all at composite bases, and no nearest-square tie or strict disagreement. This computation illustrates the boundary convention. The asymptotic estimate follows from the argument above.
