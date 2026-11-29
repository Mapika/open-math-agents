# An effective upper bound for the number of inputs with small divisor sum

Let $I(x)=\#\{k\ge1:\sigma(k)\le x\}$ for real $x\ge0$. For all $x$,
$$
I(x)\le \frac{33482176791503}{49092836607360}\,x+12757
       \le 0.682018\,x+12757.
$$
In particular $I(x)<0.682061x$ for $x\ge300{,}000{,}000$. This estimates the input count in Krizek’s conjecture. The asymptotic for this count is due to Erdős and Dressler. [OEIS A074753](https://oeis.org/A074753) · [Krizek’s A202275](https://oeis.org/A202275)

Take
$$
M=2^4 3^3 5^2\cdot 7\cdot 11\cdot 13\cdot 17=183783600.
$$
Set $g=\gcd(k,M)$ and write $k=gt$. Then $\gcd(t,M/g)=1$. Also
$$
\frac{\sigma(k)}k=\sum_{u\mid k}\frac1u\ge\sum_{u\mid g}\frac1u=\frac{\sigma(g)}g,
$$
so $\sigma(k)\le x$ implies $t\le x/\sigma(g)$. Writing $C_H(y)=\#\{t\ge1:t\le y,\ \gcd(t,H)=1\}$ gives
$$
I(x)\le \sum_{g\mid M} C_{M/g}(x/\sigma(g)).
$$

For $H>1$, inclusion–exclusion gives $C_H(y)=\sum_{b\mid H}\mu(b)\lfloor y/b\rfloor$. Each positive coefficient contributes at most its unfloored term. Each negative coefficient adds at most one to its unfloored term, and there are $2^{\omega(H)-1}$ negative coefficients. Hence $C_H(y)\le y\varphi(H)/H+2^{\omega(H)-1}$. For $H=1$ use $C_1(y)=\lfloor y\rfloor\le y$. Summing the additive errors over $H\mid M$, $H>1$, gives
$$
E=\tfrac12\left(\prod_{p^a\parallel M}(2a+1)-1\right)=12757.
$$
Indeed, at each prime power there is one exponent zero with weight 1 and $a$ positive exponents of weight 2.

The coefficient of $x$ factors by multiplicativity:
$$
C=\sum_{g\mid M}\frac{\varphi(M/g)}{(M/g)\sigma(g)}
 =\prod_{p^a\parallel M}
 \left[\left(1-\frac1p\right)\sum_{i=0}^{a-1}\frac1{\sigma(p^i)}
       +\frac1{\sigma(p^a)}\right].
$$
In increasing order of primes the seven factors are
$$
\frac{872}{1085},\quad\frac{473}{520},\quad\frac{449}{465},\quad
\frac{55}{56},\quad\frac{131}{132},\quad\frac{181}{182},\quad\frac{305}{306}.
$$
Multiplication gives the fraction in the bound. The [exact arithmetic check](input-bound.py) also verifies the decimal inequalities as rational comparisons.
