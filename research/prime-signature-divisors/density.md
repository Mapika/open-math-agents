# Murthy’s prime-signature equation holds on a set of density zero

Let $F(n)$ be the sum, over the prime signatures of divisors of $n$, of the least divisor of each signature. The signature is the multiset of positive prime exponents. The divisor 1 contributes once. Amarnath Murthy conjectured that $F(n)=2n$ only at $n=18$. [Murthy's sequence](https://oeis.org/A086469) · [Registered conjecture](https://github.com/lefttosolve2/open-math-agents/pull/15634)

**Theorem.** For every fixed $0<c<\sqrt{2}$, the number of positive $n\le X$ satisfying $F(n)=2n$ is
$$
 O_c\!\left(X\exp\{-c\sqrt{\log X\,\log\log X}\}\right).
$$
In particular the conjectured classification holds on a set of natural density one. For each fixed initial cofactor $m$, only finitely many products of $m$ and any number of distinct primes larger than all primes of $m$ can satisfy the equation. This permits arbitrarily many appended primes. The earlier [structural results](proof.md) treat two prime factors, one repeated prime and one appended prime power. The uniqueness of 18 in the entire set of positive integers remains open.

## Adjoining primes

Let $G(m)$ be the sum of signature minima restricted to the divisors using every prime of $m$. Equivalently these are the signatures of length $\omega(m)$. Put $G(1)=F(1)=1$. If $q$ is prime and larger than every prime of $m$, then
$$
 F(mq)=F(m)+qG(m),\qquad G(mq)=qG(m).
$$
Indeed any divisor containing $q$ but missing a prime $p$ of $m$ can have its factor $q$ replaced by $p$. This gives a strictly smaller divisor of $m$ of the same signature. Thus all minima of length at most $\omega(m)$ are unchanged. The remaining divisors use all primes of $mq$. Removing $q$ removes exactly one exponent 1, giving a bijection of full-support signatures and dividing each corresponding minimum by $q$.

For appended primes $q_1<\dots<q_k$ put $Q_0=1$ and $Q_j=\prod_{i=1}^j q_i$. Induction gives
$$
 F(mQ_k)=F(m)+G(m)\sum_{j=1}^k Q_j .
$$
If $k\ge1$ and this equals $2mQ_k$, the positive integer $2m-G(m)$ equals
$$
 \frac{F(m)}{Q_k}+G(m)\sum_{j=1}^{k-1}\frac{Q_j}{Q_k}
 \le \frac{F(m)+2G(m)}{q_k}.
$$
The sum is bounded by a geometric series since each earlier prime is at least 2. Both $F(m)$ and $G(m)$ are sums of distinct divisors of $m$ and at most $m^2$. Consequently **the largest appended prime is at most $3m^2$**, which gives the finiteness assertion for every fixed $m$.

## Counting possible solutions

Let $\Psi(U,v)$ count positive integers at most $U$ supported on primes at most $v$, including 1 if $U\ge1$. Group solutions $2\le n\le X$ by their largest prime $q$, using intervals $y<q\le2y$ with $y=1,2,4,\ldots$.

If $q$ occurs once, write $n=mq$. Then $m\le X/y$ has all its primes at most $2y$, and
$$
 q(2m-G(m))=F(m)>0.
$$
Thus each $m$ determines at most one $q$. This uniqueness also follows from Theorem 2 in the earlier [fixed-cofactor proof](proof.md). There are at most $\Psi(X/y,2y)$ solutions of this kind in the interval. If $q^2\mid n$, then $n/q^2\le X/y^2$ also has all prime factors at most $2y$. Using at most $2y$ choices for $q$, this case contributes at most $2y\Psi(X/y^2,2y)$.

Put $L=\log X$, $T=\sqrt{L\log L}$ and fix $c^2/4<a<1/2$. For each interval set $t=\log y$, $v=2y$ and $\alpha=\min(1/2,a\log L/\log v)$. We may take $X$ sufficiently large and $1\le y\le X$. At $s=1+1/\log v$ the Euler product and integral test give
$$
 \sum_{p\le v}\frac1p\le e\sum_{p\le v}p^{-s}\le e\log\zeta(s)\le e\log(1+\log v).
$$
For $p\le v$ we have $p^{-1+\alpha}\le L^a/p$ and $p^{-1+\alpha}\le2^{-1/2}$. Consequently, uniformly in the interval,
$$
 \log\prod_{p\le v}(1-p^{-1+\alpha})^{-1}
 \ll L^a\log(1+\log v)\ll L^a\log L=o(T).
$$
For $U\ge1$ the inequality $1\le(U/n)^{1-\alpha}$ for $n\le U$ bounds $\Psi(U,v)$ by $U^{1-\alpha}$ times this product. The bound also holds for $0<U<1$ since the count is zero.

Substituting the two values of $U$ shows that their combined contribution to the bin is at most
$$
 3X\exp\{-t-\alpha L+2\alpha t+o(T)\}.
$$
Here $2\alpha t\le2a\log L=o(T)$. If $\alpha=1/2$, the loss $t+\alpha L$ is at least $L/2$. Otherwise AM–GM gives
$$
 t+\alpha L=(t+\log 2)+\frac{aL\log L}{t+\log 2}-\log 2
 \ge 2\sqrt a\,T-\log 2 .
$$
Summing the $O(L)$ bins costs a factor $\exp(o(T))$. Since $c<2\sqrt a$, this establishes the claimed estimate.

There is also a direct comparison with a classical counting function. Let $T_0(X)$ count integers $2\le z\le X$ whose largest prime factor $P(z)$ occurs at least twice. Solutions with repeated largest prime are already counted. For a solution $n=mq$ with singly occurring largest prime and $m>1$, send $n$ to $z=mP(m)\le n$. Then $P(z)=P(m)$ and $P(z)^2\mid z$. From $z$ we recover $m=z/P(z)$, and the one-prime identity recovers $q$ uniquely. This is injective within the singly occurring case. Neither 1 nor a prime solves the equation, since $F(1)=1$ and $F(q)=1+q$. Thus the number of solutions is at most $2T_0(X)$ for every $X$. The known estimates of Ivić and Pomerance for $T_0(X)$ also imply the displayed bound. The self-contained dyadic proof uses the classical Rankin method. [Ivić, equations (3.1)–(3.2)](https://arxiv.org/pdf/math/0311056) · [Ivić–Pomerance, original paper](https://math.dartmouth.edu/~carlp/paper48.pdf)
