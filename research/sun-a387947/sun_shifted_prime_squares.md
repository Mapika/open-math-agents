# Many equal shifted prime squares for almost every modulus

Let $a(n)$ count pairs of distinct primes $q<p\le n$ such that $(p-1)^2\equiv(q-1)^2\pmod n$. Zhi-Wei Sun conjectured $a(n)>0$ outside $1,2,4,9,25$. The following quantitative result concerns how often there are many witnesses. [Sun's sequence A387947](https://oeis.org/A387947)

**Theorem.** There is an absolute constant $c>0$ such that, for all but $O(X/\log\log X)$ integers $3\le n\le X$,
$$a(n)\ge c\,n/(\log n)^2.$$
For every fixed $\eta>0$, on a set of natural density one the stronger bound
$$a(n)\ge \frac{n}{(\log n)^2}(\log\log n)^{\log 2-\eta}$$
holds. All logarithms are natural.

The analytic input is Juho Salmensuu's mean estimate for representations by two primes in specified arithmetic progressions. We use his unrestricted sum over moduli in Theorem 1.4; an almost-all-moduli statement with uncontrolled exceptional small primes would be insufficient. [Salmensuu, Theorem 1.4 and §2](https://arxiv.org/pdf/2106.00778)

## Producing pairs from a small divisor

It is enough to work on $X/2<n\le X$. Put $Y=\log X$. Suppose $r\mid n$ for some prime $5\le r\le Y$, and write $m=n/r$. Use every integer $k$ with $r/8\le k\le r/2$ for which $1+km$ is a unit modulo $r$. There are $\gg r$ such integers, uniformly in $m$: at most one residue is excluded when $r\nmid m$, and none otherwise. The interval has length $3r/8$; for $r=5,7$ it already contains at least two integers.

Let $1\le b<r$ represent that unit and set
$$T=2km+2=rh+2b,\qquad h=2(km+1-b)/r.$$
Uniformly in this range $h\gg X/r$ and $h\le4X$ for large $X$. A representation $T=p+q$ by distinct primes both congruent to $b\pmod r$ gives $r\mid p-q$ and $m\mid p+q-2$. Multiplying these divisibilities proves $n\mid(p-1)^2-(q-1)^2$, even if $r\mid m$. Both primes are at most $T-2=2km\le n$. For a fixed $n$ different choices of $(r,k)$ give different sums, because $k/r$ is in lowest terms and $T=2n(k/r)+2$. Their prime-pair counts add.

## Controlling Goldbach exceptions

Write $W_{r,b}(h)$ for Salmensuu's sum of $\Lambda(ru+b)\Lambda(rv+b)$ over $u+v=h$ for the two identical reduced residues $b$. His main term is
$$M_{r,b}(h)=\frac{r^2}{\varphi(r)^2}\mathfrak S_r(rh+2b)\,h.$$
For even $rh+2b$ and odd $r$, the singular series is bounded below by the positive absolute constant $\prod_{p>2}(1-1/(p-1)^2)$: the factor at two is positive and factors for primes dividing the target are at least one. For any $B>0$, his Theorem 1.4 with upper limits $N=\lceil4X\rceil$, $R=Y$ gives
$$\sum_{5\le r\le Y\atop r\ {\rm prime}}\ \sum_{b=1}^{r-1}\ \sum_{h\le N}|W_{r,b}(h)-M_{r,b}(h)|\ll_B X^2Y^3/(\log X)^B.$$
Here the published bound is $O_B(N^2R^2/(\log N)^B)$, with the maximum over the first residue and the sum over the second. To sum diagonal residue pairs, we pay at most $Y$ extra. Its condition $R\le(RN)^{1/2}/(\log N)^{2A}$ holds for every fixed $A$ when $X$ is large.

If $W<M/2$ at an index used in the construction, it contributes $\gg X/Y$ to this error. For fixed $r,b,h,k$ the sum $rh+2b=2kn/r+2$ determines $n$; at most $Y$ choices of $k$ can use a given index. Thus at most $O_B(XY^5/(\log X)^B)$ integers in the dyadic interval use even one bad index. Fix $B=10$. At every remaining integer and for every admissible $r,k$ the weight is $W\gg X/r$. Terms with either summand a proper prime power have total weight $O(\sqrt X(\log X)^3)$: there are $O(\sqrt X\log X)$ possible powers up to $O(X)$, each fixing the other summand. Equal summands cost at most $O((\log X)^2)$. Dividing the remaining weight by $2(\log(5X))^2$ and summing the $\gg r$ choices of $k$ for every $r$ gives
$$a(n)\gg \omega_Y(n)\frac{n}{(\log n)^2},\qquad
\omega_Y(n)=\#\{r\text{ prime}:5\le r\le Y,\ r\mid n\}.$$

The number of $n\le X$ with $\omega_Y(n)=0$ is at most
$$X\prod_{5\le r\le Y\atop r\ {\rm prime}}(1-1/r)+O(2^{\pi(Y)})\ll X/\log Y.$$
Inclusion–exclusion costs at most one rounding error per divisor. The reciprocal of the product over all primes up to $Y$ contains $\sum_{j\le Y}1/j$ upon expansion; removing 2 and 3 costs only a constant. Also $2^{\pi(Y)}\le 2^{Y}=X^{\log 2}$, where logs are natural. This proves the first bound on the dyadic interval.

## Using squarefree divisors to count more pairs

Extend the same argument to squarefree divisors $d\mid n$, $11\le d\le Y$, with all prime factors at least 11. Now require both $\gcd(k,d)=1$ and $\gcd(1+km,d)=1$, where $m=n/d$ and $d/8\le k\le d/2$. For each prime $l\mid d$ these exclude at most two residue classes. Inclusion–exclusion and the Chinese remainder theorem give the count
$$\frac{3d}{8}\prod_{l\mid d}(1-\nu_l/l)+O(3^{\omega(d)}),$$
where $\nu_l\le2$ is the number of excluded classes. Each product of congruences has an interval count differing by at most a constant from its length divided by its modulus. The main term is $\gg d(9/11)^{\omega(d)}$, whereas $\omega(d)\le\log d/\log11$. This dominates the error uniformly as $d\to\infty$ because $3/(9/11)<11$. Thus, outside an absolute bounded range of divisors, there are $\gg d\prod_{l\mid d}(1-2/l)$ admissible $k$.

Salmensuu's theorem sums over composite moduli as well. The previous diagonal-error estimate and the exceptional count hold with $r$ replaced by all these $d$. For each good index keep the factor $(d/\varphi(d))^2$ in the main term: the prime-pair count for each $k$ is $\gg (d/\varphi(d))^2 X/(d(\log X)^2)$. Summing over $k$ gives $\gg X/(\log X)^2$ for each such divisor, since
$$\left(\frac d{\varphi(d)}\right)^2\prod_{l\mid d}(1-2/l)=\prod_{l\mid d}(1-1/(l-1)^2)\gg1.$$
The fractions $k/d$ are reduced. Pairs from different choices still have different sums.

To count useful divisors, put $L=\log\log Y$, $z=Y^{1/L^2}$, and let $V$ count primes $11\le l\le z$ dividing a uniform integer on $(X/2,X]$. Set $\mu=\sum_{11\le l\le z}1/l$ over primes. Taking logarithms in the Euler product lower bound above gives $\mu\ge\log\log z-O(1)=L-2\log L-O(1)$. For the matching order of magnitude upper bound, take $s=1+1/\log z$. Then
$$\mu\le e\sum_{l\ {\rm prime}} l^{-s}\le e\log\zeta(s)\le e\log(1+\log z)=O(L).$$
The last inequality follows by integral comparison. The mean of $V$ is $\mu+O(z/X)$, and its variance is $O(\mu+z^2/X)$, by counting multiples of individual primes and of distinct prime products. Chebyshev's inequality gives $|V-\mu|\le L^{3/4}$ outside a proportion $O(L^{-1/2})$. For these integers $(1-o(1))L\le V\le L^2$, so the product of all $V$ primes is at most $z^{L^2}=Y$. All $2^V$ squarefree divisors of that product divide $n$ and lie below or at $Y$. Removing the bounded initial range of divisors leaves at least $(\log Y)^{\log 2-o(1)}$ of them. Their separate prime-pair counts prove the density-one assertion, with absolute constants absorbed by the fixed $\eta$. Summing both dyadic estimates down to $\sqrt X$ and absorbing smaller integers gives the two claims up to $X$.

## Two thin families where positivity remains a real constraint

GH from MO identified the prime-square equivalence in October 2025 in response to Sun, who observed the even-modulus Goldbach construction. [Original discussion](https://mathoverflow.net/questions/501545/a-mysterious-recurrence-for-primes/501547#501547)

Earlier public Lean reductions already isolate both families. PR 12958 proves the prime-square collision equivalence, PR 21455 isolates Goldbach for twice an odd prime, and PR 16396 uses the two complementary divisors of the difference of squares. The formulas below count the corresponding witnesses. Our estimate above applies Salmensuu's theorem to those divisor conditions across all moduli. [Prime-square reduction](https://github.com/lefttosolve2/open-math-agents/pull/12958) · [Twice-prime reduction](https://github.com/lefttosolve2/open-math-agents/pull/21455) · [Divisor reduction](https://github.com/lefttosolve2/open-math-agents/pull/16396)

For an odd prime $\ell$, let $s(\ell)$ count primes $p\le\ell^2$ with $p\equiv1\pmod\ell$. Then
$$a(\ell^2)=\binom{s(\ell)}2.$$
Indeed $0<p-q<\ell^2$, so the difference alone cannot supply $\ell^2$. Nor can $p+q-2$ supply it: that sum is strictly below $2\ell^2$, and equality to $\ell^2$ would require one even prime and the other equal to $\ell^2$. Both factors must therefore be divisible by $\ell$, equivalently $p\equiv q\equiv1\pmod\ell$. The converse follows by multiplication.

For $n=2\ell$ with $\ell$ an odd prime, $a(n)$ equals the number of unordered Goldbach representations of $2\ell+2$ by distinct primes. A collision excludes the prime 2 by parity. The difference of two distinct odd primes up to $2\ell$ cannot be a multiple of $\ell$, since that difference is positive, even and less than $2\ell$. Their even sum minus two must then be $2\ell$, the only positive even multiple of $\ell$ below $4\ell$. Conversely every such representation lies within the bound and gives a collision. An equal pair would be $\ell+1,\ell+1$, which is composite. The assertion for every prime root remains open.

Both thin families have separate almost-all conclusions, where the density is taken among primes. Fouvry’s Lemma 7 implies
$$a(\ell^2)\asymp \ell^2/(\log\ell)^2$$
for all but $O(R/(\log R)^2)$ prime roots $\ell\asymp R$ in a dyadic block. Indeed choose $K=0.51<17/32$, $s=1$, and $x=R^2/16$ in that lemma. We have $R<x^K$ for large $R$ and $2x\le\ell^2$ throughout the dyadic block (even under the convention $R/2<\ell\le R$). Outside the lemma's exceptional set of moduli this gives $s(\ell)\gg x/(\varphi(\ell)\log x)\gg \ell/\log\ell$. The Brun–Titchmarsh inequality applied up to $\ell^2$ gives the reverse upper bound for every sufficiently large prime $\ell$. Use the binomial counting formula and the prime number theorem to obtain relative density one. [Fouvry, Lemma 7](https://msp.org/ant/2013/7-5/ant-v7-n5-p07-p.pdf) · [Montgomery–Vaughan, Brun–Titchmarsh bound](https://doi.org/10.1112/S0025579300004708)

Likewise $a(2\ell)\gg \ell/(\log\ell)^2$ for all but $O_A(R/(\log R)^A)$ primes $\ell\asymp R$, for every fixed $A$. Use the modulus-one term of Salmensuu’s Theorem 1.4 with $N=\lceil 5R\rceil$. Its absolute error summed over shifts is $O_B(R^2/(\log R)^B)$. At even targets $2\ell+2$ the main term is $\gg R$ and different $\ell$ give different shifts. Thus only $O_B(R/(\log R)^B)$ targets have less than half the main term. Removing proper prime powers and dividing out the logarithmic weights as above gives the bound, using the exact Goldbach equivalence. [Salmensuu, Theorem 1.4](https://arxiv.org/pdf/2106.00778)

[Exact checks against direct prime-pair counting](sun_shifted_prime_squares.py)
