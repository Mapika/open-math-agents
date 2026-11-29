# Counting integers whose squarefree kernel is a primorial

Write C(X) for the number of positive integers up to X whose prime divisors form an initial segment of the primes, including 1. With L = log X, B = log L and c = log 2, we have
$$
 \log C(X)=c\frac L B+c(1+c)\frac L{B^2}+o(L/B^2).
$$
In particular the empirical scale $\exp(O(\sqrt{\log X}))$ in the comments to A394258 and A396456 is too small. The count is subpolynomial. These estimates address the counting heuristic supporting the proposed list of repeated prime gaps; deciding whether that list is exhaustive requires information about the locations of the integers as well. The function C is A377028, and its underlying set is A055932. Daniel Forgues pointed out the connection with compositions of the number of prime factors in 2011. [A377028](https://oeis.org/A377028) · [A055932](https://oeis.org/A055932) · [A394258](https://oeis.org/A394258) · [A396456](https://oeis.org/A396456)

**The maximum finite product.** Set $y=L/2$ and $s=c/\log y$. For a fixed support consisting of the first $k$ primes let
$$
 F_k(s)=\prod_{i=1}^k(p_i^s-1)^{-1}.
$$
This is the sum of $n^{-s}$ on positive exponent vectors of that support. It increases up to $k=\pi(y)$ and decreases thereafter, with a possible tie at $p_i=y$. Write $F_*$ for this maximum. Then
$$
 \log F_*= (2c+o(1))\frac y{(\log y)^2}.
$$
Indeed primes $p\le y/(\log y)^4$ contribute at most $O(y\log\log y/(\log y)^4)$ since $p^s-1\ge s\log 2$. For the remaining primes put $v=s\log(y/p)$. The function $-\log(2e^{-v}-1)=2v+O(v^2)$ uniformly for these $v=o(1)$. Even bounding the quadratic remainder by its maximum times $\pi(y)$ gives $o(y/(\log y)^2)$. Partial summation and the prime number theorem give $\sum_{p\le y}\log(y/p)=\int_2^y\pi(u)\,du/u\sim y/\log y$; omission of the small primes changes this sum by $O(y/(\log y)^3)$. This proves the product estimate. Only $k\le L/\log 2$ can occur through X. Summing $X^s F_k$ gives $\log C(X)\le sL+\log F_*+O(\log L)$.

**Matching lower bound.** Independently for each prime $p\le p_k$ take $E_p\ge1$ geometric with distribution $(1-p^{-s})p^{-(j-1)s}$ at $j$. The integer $n=\prod p^{E_p}$ then has probability $n^{-s}/F_k$. Write $S_k=\log n$ and $\mu_k=\mathbb E S_k=\sum_{p\le p_k}\log p/(1-p^{-s})$. For fixed $a>0$ and $k=\pi(ay)$, $\mu_k=(2a+o(1))y$. On $y/(\log y)^4<p\le ay$ the denominator is $1/2+o(1)$ uniformly and the prime number theorem applies to the sum of $\log p$. On the remaining primes each summand is $O(\log y)$, by $u/(1-e^{-u})=O(1)$ for $0<u\le 2$ and $u=s\log p$.

Choose the largest $k$ with $\mu_k\le L-2L^{2/3}$. The preceding estimate and monotonicity imply $p_k/y\to1$, and the next mean increment is $O(\log y)$. Therefore $\mu_k=L-2L^{2/3}+O(\log y)$. Also $\log F_k=\log F_*+o(y/(\log y)^2)$. The symmetric difference of the prime intervals has $o(y/\log y)$ primes by the prime number theorem, and on it $|\log(p^s-1)|=o(1/\log y)$ by $p/y\to1$ uniformly.

The variance of each $E_p\log p$ is at most $(\log p/(1-p^{-s}))^2=O((\log y)^2)$. Hence $\operatorname{Var}S_k=O(y\log y)$. Chebyshev's inequality gives probability $1-o(1)$ to $L-4L^{2/3}\le S_k\le L$. Each vector in that interval has probability at most $e^{-s(L-4L^{2/3})}/F_k$. This gives $\log C(X)\ge sL+\log F_*-o(L/B^2)$. Finally $sL=cL/(B-c)=cL/B+c^2L/B^2+O(L/B^3)$ and $\log F_*=(c+o(1))L/B^2$, proving the displayed formula.

**Typical support and the classical smooth-number estimate.** For fixed support, $C_k(X)=\Psi(X/(p_k\#),p_k)$, where $\Psi(x,y)$ counts the positive integers up to $x$ with largest prime factor at most $y$. In this fixed-proportion regime the entropy formula below already follows from Theorem 1 of Erdős and van Lint (1966), which credits de Bruijn’s smooth-number asymptotic. We include the direct composition argument to make the concentration over all support lengths explicit. [Erdős and van Lint, *On the number of positive integers ≤ x and free of prime factors > y*](https://pure.tue.nl/ws/files/2186886/593443.pdf). In fact for any $0<\alpha<1$ and $k=\lfloor\alpha L/B\rfloor$, the count $C_k(X)$ with precisely the first $k$ primes as support satisfies
$$
 \log C_k(X)=(H(\alpha)+o(1))L/B,\qquad
 H(u)=-u\log u-(1-u)\log(1-u).
$$
Put $M=L/B$ and $m=\lfloor L/\log(2L)\rfloor$. By the prime number theorem $p_m<2L$ for all sufficiently large X. Every composition of $m$ into $k$ positive parts is feasible, giving at least $\binom{m-1}{k-1}$ integers. For the upper bound separate the first $j=\lfloor M/B^2\rfloor$ prime exponents. There are at most $(1+L/\log2)^j=\exp(o(M))$ choices for them, even allowing zero values. All remaining exponents sum to at most $m'=\lfloor L/\log(j+1)\rfloor=(1+o(1))M$, since $p_i\ge i+1$. For $k>j$ there are at most $\binom{m'}{k-j}$ positive vectors of length $k-j$ and total at most $m'$. The entropy formula for binomial coefficients now gives the result. Uniformly, the same upper bound applies with entropy argument $(k-j)/m'$ including the endpoints, and for $k\le j$ the head count alone suffices. Thus support sizes outside $(1/2\pm\delta)M$ account for an exponentially small proportion on the M scale for every $\delta>0$. On a proportion tending to one of these integers, the largest prime factor is $(1/2+o(1))\log X$ in the sense of convergence in probability.
