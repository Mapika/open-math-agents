# Cube-product partitions and their exceptional primes

Felix Huber’s sequence counts sorted triples of positive integers with sum $n$ and cube product. Charles Greathouse conjectured that every $n>176$ has such a triple. It suffices to settle the conjecture for primes $p>176$ congruent to 5 or 11 modulo 24. Unconditionally, the number of positive integers $n\le X$ without such a triple is $O(X/(\log X)^{3/4})$. [Source and finite data](https://oeis.org/A375580)

An additional [discriminant-1272 prime family](prime-family.md) sharpens the exponent in the exceptional-count bound to 55/64.

## Prior work on the prime question

The prime case was posed publicly in June 2012 by bindhervel, who attributed it to Prof. Gandhi’s notebook. In that discussion, Zander proposed the binary-form method and the discriminant-eight form, and David Speyer identified the Eisenstein family. In August 2014 Will Jagy gave both positive quadratic-form constructions below and explicitly identified 5 and 11 modulo 24 as the remaining prime classes. He also studied additional forms within those classes. The contributions here are a Lean formalization, a finite certificate and scaling argument for the all-integer statement, and a written quantitative deduction about the number of exceptions. The two prime-family constructions are due to the earlier discussion. [Original question](https://math.stackexchange.com/questions/158595) · [Zander’s 2012 comment](https://math.stackexchange.com/questions/158595#comment368875_158595) · [Speyer’s forms](https://math.stackexchange.com/a/904251) · [Jagy’s positive representations](https://math.stackexchange.com/a/904637)

## Constructing partitions of primes

A representation $p=u^2+uv+v^2$ with positive $u,v$ gives the triple $(u^2,uv,v^2)$, whose product is $(uv)^3$. Every prime $p\equiv1\pmod3$ has this representation by the classical Eisenstein norm theorem. For the positive convention, start with integral coordinates, and rotate by a unit into the closed 60-degree sector spanned by $1$ and $e^{i\pi/3}$. A point on either boundary has square norm and cannot represent a prime. The accompanying Lean file proves the norm theorem directly by a pigeonhole argument. [Trifković, *Algebraic Theory of Quadratic Numbers*, §1.4](https://pi.math.cornell.edu/~hatcher/TN/Algebraic%20Theory%20of%20Quadratic%20Numbers%2C%20Trifkovic%2C%202013.pdf)

If $p\equiv1,7\pmod8$, choose a square root of 2 modulo $p$. Two distinct pairs in the integer box $[0,\lfloor\sqrt p\rfloor]^2$ have the same image modulo $p$ under $(i,j)\mapsto i-j\sqrt 2$. For their coordinate differences $a,b$, the nonzero multiple $a^2-2b^2$ of $p$ lies strictly between $-2p$ and $p$. Nonvanishing follows from the irrationality of $\sqrt2$. It follows that $2b^2-a^2=p$, and $0<|a|<|b|$ since $a^2,b^2<p$ and $p$ is odd. Set $s=|a|$, $t=|b|-|a|$. Then $p=s^2+4st+2t^2$, and the three terms have product $(2st)^3$. The box construction is due here to Pablo’s 2015 exposition of Thue’s argument, with the sharp norm interval pointed out by Diego in 2021. [Original discussion](https://mathoverflow.net/questions/197918/what-is-known-about-primes-of-the-form-x2-2y2)

Together these constructions cover the reduced residue classes $1,7,13,17,19,23$ modulo 24. The prime 3 has the partition $1+1+1$.

## Reducing composite inputs

Multiplying all three parts by $c\ge1$ multiplies the cube root of their product by $c$. Thus all positive multiples of an integer with a partition have one. Every $2\le m\le176$ outside the list
$$B=\{2,4,5,8,11,16,22,32,44,88,176\}$$
has an explicit partition in the Lean certificate. For every $u,v\in B$ with $uv>176$ the same certificate supplies a partition of $uv$. Each witness consists of the first two parts and a cube root. The sum fixes the third part, and the verifier checks the order, positivity and product.

If there is a counterexample greater than 176, let $n$ be the least. If $n=uv$ with $1<u,v<n$, each factor greater than 176 has a partition by minimality. Each smaller factor outside $B$ has one by the certificate. Either situation gives a partition of $n$ by scaling. When both factors belong to $B$, the product certificate applies. Thus $n$ is prime and belongs to one of the two remaining classes. Conversely, the original conjecture directly implies each of those prime cases. [Registered theorem](https://github.com/lefttosolve2/open-math-agents/pull/17323)

## How many exceptions can remain?

Let $f(n)$ indicate the positive integers all of whose prime factors belong to $S=\{2\}\cup\{p\text{ prime}:p\equiv5,11\pmod{24}\}$. Every positive integer without a partition belongs to this set, since any divisor with a partition gives one for the whole integer. The observation applies to every integer separately and uses neither of the two open prime hypotheses.

The indicator is completely multiplicative. Expanding $\log n$ as a sum over prime powers gives
$$\sum_{n\le X} f(n)\log n
=\sum_{m\le X} f(m)\sum_{\substack{p^j\le X/m,\ p\in S\\j\ge1}}\log p
\ll X\sum_{m\le X}\frac{f(m)}m.$$
Here we used the elementary Chebyshev upper bound $\sum_{p^j\le y}\log p\ll y$. The Euler product over allowed primes up to $X$ bounds the last sum. Each of the two reduced progressions supplies an Euler product of order $(\log X)^{1/8}$, since $\varphi(24)=8$. The prime 2 supplies a bounded factor. Thus the weighted sum on the left is $O(X(\log X)^{1/4})$. The integers below $\sqrt X$ contribute at most $\sqrt X$ to the unweighted count; each larger one has logarithm at least $(\log X)/2$. This proves the claimed $O(X/(\log X)^{3/4})$ bound and in particular establishes the conjectured positivity for a set of natural density one. The quantitative density bound is a written consequence of the constructions. The Lean submission formalizes the exact reduction to the two prime classes. [Williams, *Mertens’ Theorem for Arithmetic Progressions*, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)
