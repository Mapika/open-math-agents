# How often can the prime-factor shift fail to preserve mutinous numbers?

For a positive integer $N$, let $S(N)$ replace every prime factor, with multiplicity, by the next prime. Write a mutinous number as $N=p^k c$, with $p$ its largest prime, $k\ge1$, $p\nmid c$ and $c>p$. In 2017 David Corneth conjectured that $S(N)$ is always mutinous. For every $\varepsilon>0$, the number of counterexamples $N\le X$ is
$$
O_\varepsilon\bigl(X^{57/200+\varepsilon}\bigr).
$$
Moreover, every sufficiently large counterexample **cofactor** $c$ must be a product of exactly two primes, and its smaller prime factor is $\gg c^{19/40}$. The size qualification here applies to $c$; one exceptional cofactor, if it existed, would generate infinitely many full inputs. [A027854](https://oeis.org/A027854)

**The interval obstruction.** Let $p'$ be the next prime after $p$. The largest prime factor of $S(N)$ is $p'$, appearing to exactly the power $k$, since the prime-successor map is strictly increasing. The remaining cofactor is $S(c)$. The integer $c>p$ has all its prime factors below $p$, so it is composite. Its shift is composite too, so failure is exactly
$$
p<c<S(c)<p'.
$$
Conversely, given a composite $c$ with no prime in $(c,S(c))$, let $p$ be the prime immediately preceding $c$. Its successor exceeds $S(c)$, and $p$ exceeds the largest prime factor $q$ of $c$. Indeed, $c\ge 2q$, and Bertrand's postulate supplies a prime strictly between $q$ and $2q$. Thus every $p^k c$, $k\ge1$, fails, and these are all the failures. This identifies Corneth's conjecture with the same prime-gap obstruction that Antti Karttunen identified in 2021 for Meyers' older conjecture. [A003961, comments and references](https://oeis.org/A003961)

**Counting the full inputs.** Factor $c=AB$ with $A,B>1$. Shifting the factors strictly increases each integer factor, so
$$
S(c)=S(A)S(B)\ge(A+1)(B+1)\ge c+2\sqrt c+1.
$$
Thus the unique prime gap containing an exceptional $c$ has length strictly larger than $2\sqrt p$. For $Y\le p<2Y$ the total length of all prime gaps of length at least $\sqrt Y$ is $O_\eta(Y^{57/100+\eta})$ for every $\eta>0$, by Järviniemi's theorem. Each gap of length $D$ contains at most $D$ candidate integers $c$. Because $p<c$ and $p^kc\le X$, the left prime $p$ is less than $\sqrt X$. Summing the gap lengths over dyadic $Y\le\sqrt X$ bounds the number of pairs $(p,c)$ by $O_\eta(X^{57/200+\eta/2})$. Each pair admits at most $\log_2 X$ exponents $k$. Absorbing this factor gives the claimed bound. [Olli Järviniemi, *On large differences between consecutive primes*](https://arxiv.org/abs/2212.10965)

**The cofactor shape.** The Baker–Harman–Pintz theorem implies $p'-p\ll p^{21/40}$ for large $p$. Any exceptional $c$ lies between $p$ and $p'<2p$ by Bertrand, so large $c$ gives large $p$. If $q$ is the least prime factor of $c$, then raising even just this one factor by 1 increases the product by $c/q$. Hence
$$
\frac c q\le S(c)-c <p'-p\ll c^{21/40},
\qquad q\gg c^{19/40}.
$$
Three or more prime factors, counted with multiplicity, would give $q\le c^{1/3}$, which is incompatible for large $c$. A composite with exactly two prime factors can include a prime square. The finite and large exceptional sets may both be empty; the upper bound does not settle the universal conjecture. [R. C. Baker, G. Harman and J. Pintz, *The difference between consecutive primes, II*](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf)

**An explicit verified range.** The same factor-pair inequality gives $S(c)\ge(\sqrt c+1)^2$. If a gap from $p$ to $p'$ causes a failure then $p'>S(c)>(\sqrt p+1)^2$. Visser's verification of Andrica's inequality for every prime $p<2^{64}$ therefore excludes every mutinous input with largest prime below $2^{64}$. In particular there is no exception for $N\le2^{128}$, because $N=p^kc>p^2$. This range uses the published maximal-gap verification. [Matt Visser, *Strong version of Andrica's conjecture*](https://arxiv.org/abs/1812.02762)
