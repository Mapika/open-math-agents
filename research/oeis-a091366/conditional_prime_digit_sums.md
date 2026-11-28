# Prime digit sums inside the primes with prime digit-cube sum

For a positive integer $n$, write $N_j(n)$ for the number of occurrences of decimal digit $j$. Put

$$S(n)=\sum_{j=1}^9 jN_j(n),\qquad C(n)=\sum_{j=1}^9 j^3N_j(n).$$

Let $B(x)=\#\{p\le x:p\text{ prime},\ C(p)\text{ prime}\}$. Charles R. Greathouse IV conjectured in 2010 that the proportion of those primes for which $S(p)$ is also prime tends to zero. We prove this conditional statement and the separate assertion $B(x)/\pi(x)\to0$ appearing in the scoring declaration. [Original conjecture](https://oeis.org/A091366/internal) · [Scoring declaration](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12128)

### Uniform cancellation after selecting a digit-cube sum

Write $e(t)=\exp(2\pi i t)$ and $\|t\|$ for the distance from $t$ to an integer. Proposition 3.1 of Martin, Mauduit and Rivat gives, for real $\alpha_1,\ldots,\alpha_9$, the bound

$$\left|\sum_{p\le x} e\left(\sum_{j=1}^9\alpha_jN_j(p)\right)\right|
\ll (\log x)^3 x^{1-c_0D(\alpha)},\qquad
D(\alpha)=\|9\alpha_1\|^2+\sum_{j=2}^9\|\alpha_j-j\alpha_1\|^2,$$

where $c_0>0$ and the implied constant are independent of the frequencies. The same paper's Theorem 2.3 will supply primes of a prescribed digit profile. [Martin, Mauduit and Rivat, 2019](https://www.numdam.org/item/10.24033/bsmf.2781.pdf)

Fix an integer $d\ge2$ with $\gcd(d,54)=1$, and $1\le h<d$. Take $\alpha_j=hj/d+\theta j^3$. If $D(\alpha)=0$, the term $j=2$ gives $6\theta\in\mathbb Z$ and the first term gives $9(h/d+\theta)\in\mathbb Z$. Hence $54h/d\in\mathbb Z$, contrary to $d\nmid h$. By continuity on the compact circle $\theta\bmod1$, and finiteness of the possible $h$, there is a strictly positive lower bound for $D(\alpha)$ depending only on $d$. Fourier inversion in $\theta$ therefore yields, uniformly in the integer $t$,

$$\left|\sum_{\substack{p\le x\\ C(p)=t}} e(hS(p)/d)\right|\ll_d x^{1-\eta_d}$$

for some $\eta_d>0$, after absorbing the logarithm. Since $C(p)\le729(1+\log_{10}x)$, summing over prime $t$ and using the finite Fourier expansion for one residue gives, for every $a\bmod d$,

$$\#\{p\le x:C(p)\text{ prime},\ S(p)\equiv a\pmod d\}
=B(x)/d+O_d(x^{1-\eta_d/2}).\tag{1}$$

### Enough primes satisfy the conditioning event

Let $L=\log_{10}x$, and take $t$ to be the largest prime at most $2025L/10$. The prime number theorem gives $t\sim2025L/10$. Write $t=2025m+r$ with $0\le r<2025$, and put $y=10^{10m}$. Thus $y\le x$ and $\log y/\log x\to1$. Prescribe $N_1=m+r$ and $N_j=m$ for $2\le j\le9$. The sum of the cubes of the digits is $2025m+r=t$, since $\sum_{j=1}^9j^3=2025$. The ordinary digit sum $45m+r$ is coprime to 9 for all sufficiently large $x$, because it is congruent to the prime $t$ modulo 3.

For clarity, Theorem 2.3 of Martin, Mauduit and Rivat with all nine nonzero decimal digits prescribed gives

$$\#\{p\le y:N_j(p)=b_j\ (1\le j\le9)\}\gg \frac{y}{(\log y)^{11/2}}$$

uniformly when $b_j=(\log_{10}y)/10+O(1)$ with fixed deviation bound and $\gcd(\sum j b_j,9)=1$. In their formula the progression modulus is 9, the Gaussian factor tends uniformly to 1 for bounded deviations, and the main term is a positive multiple of $\pi(y;9,\sum j b_j)(\log y)^{-9/2}$. Here $\pi(y;9,a)$ counts primes at most $y$ congruent to $a$ modulo 9. The prime number theorem in the six fixed reduced classes modulo 9 and their error term $O(\pi(y)(\log y)^{-5+\epsilon})$, $0<\epsilon<1/2$, give the bound. Our deviations are at most 2024. We obtain

$$B(x)\ge B(y)\gg y/(\log y)^{11/2},\qquad \log B(x)/\log x\longrightarrow1.\tag{2}$$

The choice of $y$ moves the digit length to the prime target. Only the ordinary prime number theorem was needed to place that target.

### The two densities

By (1) and (2), $S(p)$ is equidistributed modulo each such fixed $d$ among primes with $C(p)$ prime. Let $d$ be the product of the primes from 5 through $z$. Summing the reduced classes bounds the upper limiting conditional proportion with $S(p)$ prime by $\varphi(d)/d$. The possible prime values $S(p)\mid d$ contribute negligibly: every number with $S(n)\le z$ has at most $z$ nonzero digits, and there are $O_z((1+\log x)^z)$ such integers through $x$. Now $\prod_{5\le\ell\le z,\ \ell\text{ prime}}(1-1/\ell)\to0$. This proves the original conjecture.

For the scoring declaration apply Proposition 3.1 directly with $\alpha_j=hj^3/d$. The term for $j=2$ in $D(\alpha)$ is $\|6h/d\|^2>0$. Fourier inversion in $h$ shows that $C(p)$ is equidistributed modulo $d$ among all primes. The values $C(p)\le z$ again have at most $z$ nonzero digits. The same product bound, with denominator $\pi(x)$, gives $B(x)/\pi(x)\to0$. $\square$
