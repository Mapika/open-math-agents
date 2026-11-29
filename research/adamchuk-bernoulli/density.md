# Adamchuk’s tangent-numerator conjecture holds at almost every index

Let $R(n)$ be the reduced numerator of the coefficient of $x^{2n-1}$ in $\tan x$, divided by the reduced numerator of the coefficient of $x^{2n}$ in $\log\sec x$. For $X\ge 16$ the number of positive $n\le X$ for which $R(n)$ fails to be a power of two is
$$
 O\!\left(\frac{X\log\log X}{\log X}\right).
$$
In particular the conjectured set has natural density one, with no assumption on Morishima’s conjecture or on any $p$-adic zero. [Adamchuk’s conjecture](https://oeis.org/A130654)

## The Bernoulli branches

Write $N_l=|\operatorname{num}(B_l)|$ for positive even $l$. Uniformly,
$$
 \log N_l \ll l\log(l+2).
$$
Indeed Euler’s formula bounds $|B_l|$ by $4l!$, and its von Staudt–Clausen denominator is a product of distinct primes at most $l+1$, hence divides $(l+1)!$. [DLMF, special values](https://dlmf.nist.gov/25.6) · [Bernoulli denominators](https://dlmf.nist.gov/24.10)

The following necessary conditions recall the prime-wise obstruction. The ratio is the positive integer $\gcd(|\operatorname{num}(T)|,2n)$, where $T=(-1)^{n-1}4^n(4^n-1)B_{2n}/(2n)!$. If an odd $p$ divides it then $p\mid n$ and $v_p(T)\ge1$. At $p=3$ the Bernoulli valuation is $-1$, while $v_3(4^n-1)=1+v_3(n)$ and the factorial absorbs $v_3(n)$. Thus $p\ge5$. Write $n=p^r u$, $p\nmid u$. Since $p\mid4^n-1$ exactly when $p\mid4^u-1$, lifting the exponent and $4^u-1<p^u$ show $v_p(4^n-1)\le r+u-1$. The factorial contains at least $2n/p$ multiples of $p$. Consequently
$$
 v_p(B_{2n}/(2n))\ge 2n/p-u-2r+2\ge n/p-2\log(2n)/\log 5.
 \tag{1}
$$
We shall also use that the valuation is positive: the first bound is at least $(2p^{r-1}-1)u-2r+2\ge1$. The principal residue $2n\equiv0\pmod{p-1}$ is impossible by von Staudt–Clausen. Put $l=2n\bmod(p-1)$, so $2\le l\le p-3$ is even, and $s=(2n-l)/(p-1)$.

Kellner’s Mahler expansion for the Kubota–Leopoldt branch is
$$
 F(s)=\sum_{j\ge0}p^j z_j\binom{s}{j},\qquad z_j\in\mathbb Z_p .
$$
At nonnegative integral $s$ it gives $F(s)=-(1-p^{2n-1})B_{2n}/(2n)$ when $2n=l+(p-1)s$. Hence $v_p(F(s))=v_p(B_{2n}/(2n))$. At $s=0$ write $t=v_p(F(0))=v_p(N_l)$, since $p$ divides neither $l$ nor the denominator of $B_l$. The expansion shows $F(s)\equiv F(0)\pmod p$ on $\mathbb Z_p$. In particular only branches with $t\ge1$ can contribute. In the monomial expansion $F(Z)=\sum_j b_j Z^j$ we have $v_p(b_j)\ge j/2$. In fact the coefficient of any monomial in $p^i z_i\binom Zi$ has valuation at least $i-v_p(i!)\ge i/2$, with degree at most $i$. This also justifies convergence in the ring of restricted power series. [Kellner, *On irregular prime power divisors*, Definition 4.2 and Proposition 4.26](https://arxiv.org/pdf/math/0409223)

## A uniform interpolation bound

Fix $p,l$ as above with $t\ge1$. If $s_1,\ldots,s_{2t+1}$ are distinct integers in $[0,2X]$, at least one satisfies
$$
 v_p(F(s_i))\le t+2t\log(2X)/\log p .
 \tag{2}
$$
To prove this, reduce each $Z^j$ modulo the monic polynomial $G(Z)=\prod_i(Z-s_i)$, taking its remainder of degree less than $2t+1$. These remainders have integral coefficients. The sum of the remainders with weights $b_j$ thus converges coefficientwise to a polynomial $Q$ over $\mathbb Z_p$ of degree at most $2t$ with $Q(s_i)=F(s_i)$. For $j\le2t$ the remainders are $Z^j$; all later $b_j$ have integral valuation strictly greater than $t$. Therefore $Q(0)\equiv F(0)\pmod{p^{t+1}}$, so $v_p(Q(0))=t$. In Lagrange’s formula for $Q(0)$ every denominator is a product of $2t$ nonzero differences of size at most $2X$, with valuation at most $2t\log(2X)/\log p$. Every numerator multiplier is integral, including when a node is zero. If all node values exceeded the bound, $Q(0)$ would have valuation greater than $t$. This proves (2).

## Counting all possible prime divisors

Count exceptional $X/2<n\le X$ for sufficiently large $X$. Set $P=\sqrt X/\log X$, $Y=\sqrt X\log X$. For $p\le P$, $t\le \log N_l/\log p\ll l\ll p$, with an absolute constant. The lower bound in (1) is at least $X/(2p)-O(\log X)$, which exceeds $t+2t\log(2X)/\log p$ uniformly since $X/p^2\ge(\log X)^2$. Distinct indices in a branch give distinct nodes $s\in[0,2X]$. By (2), each branch therefore contributes at most $2v_p(N_l)$ indices. Summing in the opposite order is essential:
$$
 \sum_{p\le P}\sum_{\substack{2\le l<p-1\\l\text{ even}}} v_p(N_l)
 \le \sum_{\substack{l\le P\\l\text{ even}}}
       \frac{\log N_l}{\log(l+1)}
 \ll P^2 .
$$
This counts all small-prime exceptions with their possible multiplicities.

For $p>Y$, put $m=n/p\le X/Y$. Now $2m<p-1$ for large $X$ and $2n\equiv2m\pmod{p-1}$, so the necessary condition $t\ge1$ gives $p\mid N_{2m}$. For each $m$ at most $\log N_{2m}/\log Y\ll m$ such primes are possible. The entire range contributes $O((X/Y)^2)$.

Finally for $P<p\le Y$ use only $p\mid n$. Dyadic prime intervals in this range cost $O(X/\log X)$ apiece by the elementary bound $\pi(2u)\ll u/\log u$ and $\log u\asymp\log X$. There are $O(\log\log X)$ intervals. Combining the ranges proves the displayed bound on $(X/2,X]$. To pass to $[1,X]$, discard $n\le\sqrt X$ at cost $\sqrt X$ and sum over the remaining dyadic scales: their logarithms are comparable to $\log X$ and their lengths form a geometric progression.
