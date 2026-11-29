# An elementary upper bound for the two prime streams

Let $q_n$ be the zero-indexed sequence of primes congruent to $3\pmod4$, or of primes congruent to $5\pmod6$. For either sequence and every $n\ge600$,
\[
q_n\le10^{10}(n+1)^2.
\]
This gives the numerical prime-growth input in the coefficient estimates for Kimberling's A225128 and A225130. The explicit AP prime number theorem of Bennett, Martin, O'Bryant and Rechnitzer already gives a stronger result. Here we use the elementary character-convolution proof of Mertens' first theorem in progressions, keeping loose constants throughout. [Earlier explicit bound](https://arxiv.org/abs/1802.00085) · [Classical convolution proof, Lecture 15](https://bpb-us-w2.wpmucdn.com/faculty.umaine.edu/dist/1/19/files/2022/08/analyticnumbertheory.pdf).

Take $Y=10^5(n+1)$ and $X=Y^2$. Write $\Lambda$ for the von Mangoldt function and $\psi(t)=\sum_{d\le t}\Lambda(d)$. At both $t=Y,X$,
\[
\psi(t)\le2t.
\]
Indeed the elementary Chebyshev bound $\psi(t)\le(\log4)t+2\sqrt t\log t$ suffices. Writing $u=t^{1/4}$ gives $\log t=4\log u\le4u$. Since $t\ge16^4$, the second term is at most $t/2$, and $\log4<3/2$. [Mathlib's Chebyshev bounds](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Chebyshev.html#Chebyshev.psi_le).

Put $A(t)=\sum_{d\le t}\Lambda(d)/d$. The factorial identity $\log(t!)=\sum_{d\le t}\Lambda(d)\lfloor t/d\rfloor$ and the estimate $t\log t-t\le\log(t!)\le t\log t$ give
\[
\log t-1\le A(t)\le\log t+2. \tag{1}
\]
The lower factorial bound follows by integrating the increasing function $\log u$ from $1$ to $t$.

Use the nonprincipal real Dirichlet character $\chi$ modulo $4$ for the first stream, and modulo $3$ for the second. In either case its nonzero values are $+1,-1,+1,-1,\ldots$ from 1 onwards. Define $H(t)=\sum_{j\le t}\chi(j)/j$, $D(t)=\sum_{d\le t}\chi(d)\Lambda(d)/d$, and $S(t)=\sum_{j\le t}\chi(j)\log(j)/j$. Pairing successive terms shows $H(X)\ge1/2$. It also gives $|H(X)-H(s)|\le1/(s+1)$ for every integer $0\le s\le X$. For $S(t)$ the term at 1 is zero. From 3 onward $\log u/u$ is decreasing and bounded by $1/2$. The sole possible term at 2 has absolute value less than $1/2$. The same alternating-sum inequality yields $|S(t)|\le1$.

Complete multiplicativity and $\sum_{d\mid j}\Lambda(d)=\log j$ give the finite identity
\[
 S(t)=\sum_{d\le t}\frac{\chi(d)\Lambda(d)}{d} H(\lfloor t/d\rfloor).
\]
At $t=X,Y$, replacement of the final factor by $H(X)$ costs at most $\psi(t)/t\le2$, since $1/(\lfloor t/d\rfloor+1)\le d/t$. Thus $|H(X)D(t)|\le3$ and $|D(t)|\le6$. From (1),
\[
 \sum_{Y<d\le X}(1-\chi(d))\frac{\Lambda(d)}{d}
 \ge \log Y-15. \tag{2}
\]

Only powers of primes with $\chi(p)=-1$ and powers of the unique prime dividing the modulus can contribute to (2). Each base $p$ costs at most $4\log X/Y$. Indeed, starting with the first positive exponent $e$ for which $p^e>Y$, the unweighted geometric sum of $p^{-j}$ for $j\ge e$ is at most $2/Y$. The factors $1-\chi(p^j)$ are at most 2 and for every base appearing below $X$ we have $\log p\le\log X$. For modulus 3 the prime 2 belongs to the negative character but lies outside the requested stream. If at most $n$ requested primes are at most $X$, there are consequently at most $n+2$ possible bases for either stream. Then the left side of (2) is at most
\[
 \frac{8(n+2)}{10^5(n+1)}\log Y\le\frac{16}{10^5}\log Y.
\]
This is strictly smaller than $\log Y-15$, since $Y\ge 60{,}100{,}000>3^{16}>e^{16}$ implies $\log Y-15>(\log Y)/16$. The contradiction supplies at least $n+1$ primes at most $X$, as required.
