# Pointwise growth for Kimberling’s ordered representations by a square and a product

Let $a(n)$ count the positive triples $x<y<z$ with $x^2+yz=n$. Then

$$
a(n)=n^{1/2+o(1)}\qquad(n\to\infty).
$$

In particular, every nonnegative integer is assumed only finitely often, as Clark Kimberling conjectured in March 2026. The argument gives no explicit last occurrence of zero or one. [A393710](https://oeis.org/A393710)

For the upper bound, there are at most $\sqrt n$ possible values of $x$ and at most $\tau(n-x^2)=n^{o(1)}$ factorizations per value with $x^2<n$. For the lower bound set $X=\lfloor\sqrt n/2\rfloor$. Whenever $2\le s\le X$ and $x$ is a nonzero root of $x^2\equiv n\pmod s$ in $[1,s-1]$, use
$$
y=s,\qquad z=(n-x^2)/s .
$$
Since $n\ge4s^2$ and $x<s$, we have $z>s$. Different moduli yield different triples. If $n=t^2$ take $x=t\bmod s$ for all $s$ not dividing $t$. This gives at least $X-1-\tau(t)$ triples.

Suppose $n$ is nonsquare. Put $m=4n$ and let $\chi=(4n/\mathord\cdot)$ be the Kronecker character modulo $m$. It has order two, including when it is imprimitive: if $n=d t^2$ with $d>1$ squarefree, it is induced from the nonprincipal real primitive character of $\mathbf Q(\sqrt d)$. In particular, $\chi(p)=1$ at an odd prime implies $p\nmid n$ and $n$ is a nonzero square modulo $p$. Set $r(v)=\sum_{d\mid v}\chi(d)$.

**Analytic input.** Pollack's Proposition 3.1 gives, uniformly for quadratic characters modulo $m$ and $X\ge m^{1/4+1/8}$, a constant $\eta>0$ such that
$$
\sum_{v\le X}r(v)=X L(1,\chi)+O(X^{1-\eta}).
$$
Our $X$ satisfies the range for all sufficiently large $n$. Siegel’s lower bound gives $L(1,\chi)\gg_\epsilon m^{-\epsilon}$ for every fixed $\epsilon>0$. For an imprimitive character, the additional Euler factors are each at least $1-1/p$, and their product is $m^{-o(1)}$. Thus $\sum_{v\le X}r(v)\ge X^{1-o(1)}$. Every $r(v)$ is nonnegative and at most $\tau(v)$. It follows that at least $X^{1-o(1)}$ distinct $v\le X$ have $r(v)>0$. These analytic estimates and the use of prime factors appearing to the first power are due to Pollack. [Pollack, Proposition 3.1 and proof of Theorem 1.3](https://www.pollack-math.net/hudson.pdf)

**Extraction of the moduli.** For such a $v$, write $v=hgs$, where $h$ contains the complete prime powers of exponent at least two, $g$ consists of the primes occurring exactly once that divide $m$, and $s$ is the product of the remaining primes. Then $g\mid m$ and $s$ is squarefree. For each $p\mid s$, the local factor $1+\chi(p)$ in $r(v)$ must be nonzero, so $\chi(p)=1$. For $s>1$, choosing one root at each prime and using the Chinese remainder theorem produces a root modulo $s$ that is coprime to $s$.

For completeness, the number of possible powerful integers $h\le W$ is $O(\sqrt W)$: write $h=u^2v^3$ with $v$ squarefree, and sum $\sqrt W/v^{3/2}$. Fix $0<\delta<1$ and put $Y=X^\delta$. By dyadic summation $\sum_{h>Y,\ h\text{ powerful}}1/h=O(Y^{-1/2})$. Hence at most $O(XY^{-1/2})$ integers $v\le X$ are divisible by a powerful $h>Y$. Discarding these leaves at least $X^{1-o(1)}$ of the previous integers for each fixed $\delta$.

For a fixed $s$, the remaining preimages number at most $O(\sqrt Y)\tau(m)$, by counting $h$ and $g$. Consequently there are at least $X^{1-\delta/2-o(1)}$ distinct $s$. Discard $s=1$ and use the root construction. As $\delta$ can be arbitrarily small and $X\asymp\sqrt n$, this proves the lower bound. The constants in the analytic lower bound may be ineffective.
