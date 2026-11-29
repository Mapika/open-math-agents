# A prime cube and a composite squarefree summand for almost all integers

Let $R(n)$ be the number of primes $p$ for which $n-p^3$ is positive, composite and squarefree. There are absolute constants $c,C>0$ such that for all sufficiently large $X$, all but at most
$$C X^{2/3}(\log X)^6$$
integers $n\in[X/2,X]$ satisfy $R(n)\ge c X^{1/3}/(\log X)^3$. In particular the number of exceptions up to $X$ to Gutkovskiy's conjectured positivity is $O(X^{2/3}(\log X)^6)$, by summing over dyadic intervals.

Gutkovskiy's 2017 problem permits every proper prime power and allows the squarefree remainder 1. Dudek and Platt's affirmative theorem uses prime squares, treats the classes other than 1 modulo 4, and permits prime remainders. Their work makes explicit a theorem of Erdős. The construction here uses cubes and enforces a composite remainder in all residue classes. [Original sequence](https://oeis.org/A287299) · [Dudek and Platt](https://arxiv.org/abs/1505.03677)

Erdős also discusses sums of a prime $k$th power and a $k$th-power-free integer. At $k=3$ this permits square factors in the remainder. Helfgott's theorem gives squarefree values of a fixed cubic polynomial at prime arguments as the prime range tends to infinity. In the present problem the polynomial $n-t^3$ varies with $n$, the prime satisfies $p^3<n$, and a specified divisor forces the remainder to be composite. [Erdős, 1935](https://doi.org/10.1112/jlms/s1-10.40.243) · [Helfgott, 2014](https://arxiv.org/abs/1112.3820)

### Producing many candidates for each integer

Put $Y=(X/4)^{1/3}$. We use the uniform prime number theorem in progressions in its Siegel–Walfisz range. For every fixed $B$, uniformly in $m\le(\log Y)^B$ and units $a\bmod m$, the number of primes $Y/2<p\le Y$ congruent to $a$ is $(1+o(1))Y/(2\varphi(m)\log Y)$. [Thorner and Zaman, §1.2](https://arxiv.org/pdf/2108.10878)

Fix a sufficiently large absolute constant $T>3$, whose size is chosen below. Given $X/2\le n\le X$, there exists a prime $\ell>T$ with $\ell\equiv2\pmod3$, $\ell\nmid n$ and $\ell\le 4\log X$ for all sufficiently large $X$. Indeed, the logarithm of the product of all eligible primes in $(T,4\log X]$, before excluding divisors of $n$, is $(2+o(1))\log X$ by the fixed-modulus prime number theorem. Their product cannot divide $n$.

Cubing permutes the units modulo $\ell$. Choose a cube root of $n$ modulo $\ell$. Since $\ell>3$ the derivative of the cube map at this root is a unit, so exactly one lift modulo $\ell^2$ has cube $n$ modulo $\ell^2$. Choose any of its other lifts. For each prime $t\le T$, choose one of $1,-1\bmod t^2$ whose cube differs from $n$ modulo $t^2$. Their cubes are distinct even for $t=2$. By the Chinese remainder theorem this specifies a unit class $b$ modulo
$$Q=\ell^2\prod_{t\le T,\ t\ \mathrm{prime}}t^2\ll_T(\log X)^2.$$
For every prime $p\equiv b\pmod Q$ in $(Y/2,Y]$, $v=n-p^3\ge X/4$ is divisible by $\ell$ exactly once, hence composite for large $X$, and avoids squares of all primes $t\le T$. Write $M=Y/(2\varphi(Q)\log Y)$. There are $(1+o(1))M$ candidate primes, uniformly in $n$, and $M\gg_T Y/(\log Y)^3$.

### Removing small and intermediate prime squares

Put $L=(\log Y)^6$ and $Z=Y/(\log Y)^4$. For $T<t\le Z$, $t\ne\ell$, we have $t<p$ for large $Y$. If $t\mid n$, no candidate can have $p^3\equiv n\pmod{t^2}$. If $t\nmid n$, there are at most three such classes of $p$ modulo $t^2$: every root modulo $t$ is a unit with nonzero derivative and hence lifts uniquely.

For $T<t\le L$, the joint modulus $Qt^2$ is at most a fixed power of $\log Y$. The uniform prime count bounds the candidates lost at $t$ by $6M/\varphi(t^2)$ for large $Y$. Take $T$ large enough that $6\sum_{t>T,\ t\ \mathrm{prime}}1/(t(t-1))<1/8$. The prime $\ell$ itself costs nothing. For $L<t\le Z$, count all integers in the at most three residue classes, obtaining in total
$$3\sum_{L<t\le Z,\ t\ \mathrm{prime}}(Y/t^2+1)\ll Y/L+Z=o(M).$$
Thus at least $M/2$ candidates per $n$ survive all squares through $Z$, including the forced prime divisor $\ell$.

### Counting the remaining failures over the interval

Count triples $(n,p,t)$ with $p$ a prime in $(Y/2,Y]$, $t>Z$ prime, and $t^2\mid n-p^3$. For a fixed $p,t$ there are at most $X/t^2+1$ such integers $n\in[X/2,X]$. Since $0<n-p^3\le X$ we have $t\le\sqrt X$. Dropping the restrictions on $n\bmod Q$ and summing gives at most
$$O\!\left(\frac{Y}{\log Y}\left(\frac XZ+\sqrt X\right)\right)$$
triples. Each $n$ with fewer than half of its $M/2$ surviving candidates genuinely squarefree accounts for at least $M/4\gg_T Y/(\log Y)^3$ triples. Division gives $O((\log Y)^2(X/Z+\sqrt X))=O(X^{2/3}(\log X)^6)$ exceptional integers, proving the claim.

The [elementary verifier](verify.py) finds 443 integers from 109 through one million without this restricted prime-cube representation; the largest is 382103. Using the full selection of proper prime powers and permissible remainders covers all 443. The universal assertion for every integer greater than 108 remains open.
