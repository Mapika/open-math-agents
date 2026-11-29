# Recurrences along squares, primes and polynomial shifts

For a nonnegative integer shift $c$, start at $a_1=1$ and form successive blocks of the reciprocals $1/(c+j)$. The first block starts at $j=2$ and stops as soon as its sum exceeds one. Each subsequent block stops as soon as its sum exceeds the preceding sum. Let $R$ consist of the shifts for which the endpoints satisfy a homogeneous linear recurrence with constant rational coefficients on some infinite tail. The order, coefficients and starting index can depend on the shift. [Kimberling's family](https://oeis.org/A225918)

**Theorem.** Fix a positive integer $d$ and a positive integer $A$. Among all polynomials $P$ in $\mathbb Z[X]$ of degree $d$ with leading coefficient $A$,
$$
\lim_{N\to\infty}\ \sup_P\sup_{b\ge0}
\frac{1}{N}\#\{1\le n\le N:P(b+n)\in R\}=0,
$$
where $b$ is an integer. For each fixed such $P$, writing $p$ for a prime,
$$
\lim_{X\to\infty}\frac{\#\{p\le X:P(p)\in R\}}{\pi(X)}=0.
$$
Negative outputs lie outside $R$. For example, the proportion of square shifts giving a recurrence tends to zero uniformly over long intervals of the square index. The proportion of primes $p$ giving a recurrence at shift $p^2$ also tends to zero as the prime cutoff grows.

**Proof.** Use the finite phase obstruction in the [density theorem](density.md). For every depth $k\ge1$ define the vector
$$
\alpha_k=(e,e^2,e^{-1},\ldots,e^{-k}).
$$
There are absolute constants $K$ and $0<\rho<1$ such that for every $k$ a Jordan measurable set $B_k$ in the $(k+2)$-torus has normalized Haar measure at most $K\rho^k$. Every $c\in R$ above a finite threshold $T_k$ satisfies $(c+3/2)\alpha_k\bmod 1\in B_k$. These constants and the threshold are independent of the sampling polynomial. This uses the finite obstruction and its measure estimate inside the density proof.

Fix $k$ and a nonzero integer vector $h$. The number $\theta=h\cdot\alpha_k$ is irrational. A rational relation, after multiplying by a common denominator and by $e^k$, would give a nonzero integer polynomial vanishing at $e$. The powers listed in $\alpha_k$ are distinct and omit exponent zero.

For any fixed irrational $\lambda$ and degree $d\ge1$, the mean of $\exp(2\pi i Q(n))$ for $1\le n\le N$ tends to zero uniformly over real polynomials $Q$ of degree $d$ with leading coefficient $\lambda$. For $d=1$ this is the geometric sum bound. For $d>1$ apply the van der Corput inequality with any fixed difference cutoff $H$. For each $1\le j<H$ the difference $Q(n+j)-Q(n)$ has fixed irrational leading coefficient $dj\lambda$. By induction its normalized sum tends uniformly to zero. The limsup of the squared supremum is at most $1/H$, and letting $H$ grow proves the claim. This is the classical Weyl differencing argument. [Weyl (1916)](https://doi.org/10.1007/BF01573464)

Apply the claim to $Q(n)=\theta(P(b+n)+3/2)$ with leading coefficient $A\theta$. It follows by the Fourier criterion that the phase vectors are uniformly distributed, uniformly over $P,b$. More explicitly, continuous upper and lower approximations to the indicator of $B_k$, followed by trigonometric polynomial approximation, give its Haar measure as the uniform limiting fraction. For every integer $c$ with $0\le c\le T_k$, the polynomial $P(b+X)-c$ has at most $d$ real roots. The contribution of these initial exceptions is at most $d(\lfloor T_k\rfloor+1)/N$ uniformly, even when $P$ changes with $N$. The limsup in the first assertion is at most $K\rho^k$ for every $k$.

For prime arguments fix $P$. Rhin's polynomial equidistribution theorem over the primes, following Vinogradov, applies to $\theta(P(X)+3/2)$ since its leading coefficient is irrational. The multidimensional Fourier criterion gives the same Haar measure for the limiting fraction of primes passing the depth-$k$ test. The finitely many initial exceptional outputs have finitely many preimages and contribute zero in relative prime density. This bounds the second limsup by $K\rho^k$. Letting $k$ grow proves both assertions. The prime assertion uses the initial segment $p\le X$. [Rhin, Acta Arithmetica 23 (1973), 217–248](https://doi.org/10.4064/aa-23-3-217-248)

For a fixed finite list of nonconstant integer polynomials with positive leading coefficients, the union bound gives simultaneous nonrecurrence for a density-one set of arguments, both among the integers and in relative density among the primes.
