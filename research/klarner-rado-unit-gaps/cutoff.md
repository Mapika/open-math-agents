# A rank slope of 4.1 for unit gaps in the Klarner–Rado orbit

Let $S$ be the distinct orbit of 1 under $f(x)=2x+1$ and $g(x)=3x+1$. Let $a(j)$ be the one-based rank of the upper endpoint of its $j$th unit gap. Then
$$
a(j)>4.1j\qquad\text{for infinitely many positive integers }j.
$$
This improves the bound $4.005$ in the preceding proof by keeping track of both forced ancestors of each exceptional unit gap. Cloitre proposed a slope “around 3.8” in 2002. The existence of a limiting slope remains open in this argument. [OEIS A073942](https://oeis.org/A073942)

Write $K(X)=\#\{n\in S:n\le X\}$ and let $U(X)$ count unit-gap endpoints at most $X$. The preceding proof classifies every endpoint as 4, an endpoint $6m+4$ with $m\in S$, or an exceptional endpoint $27t+13$. In the exceptional case it gives $t=8h+1\in S$ and $9(6h+1)\in S$, with $h\ge0$. The latter number exceeds 1 and is divisible by three, so it must have a parent under $f$. Thus
$$
v=27h+4\in S.
$$

Take $M=2^{13}3^9$ and $Q=8M$, and let $O$ be the orbit of 1 modulo $M$. Define
$$
H=\{8h+1:0\le h<M,\ (27h+4)\bmod M\in O\}.
$$
Every exceptional parameter $t$ belongs to $H$ modulo $Q$. Write $A_wx+B_w$ for the map of a word $w$ of length 36. Keep $w$ precisely when $B_w\bmod g$ occurs in the reduction of $H$ modulo $g=\gcd(A_w,Q)$. The linear congruence criterion shows that this allows any integer input that can give an exceptional residue. With all shorter words counted separately, the covering inequality becomes
$$
U(X)\le 2^{36}+K(\lfloor X/6\rfloor)
               +\sum_{w\ \mathrm{kept}}K(\lfloor X/(27A_w)\rfloor).
$$
Each admissible exceptional endpoint has one value of $t$. Repeated representations can increase the upper bound.

Set $s=26/33$. The companion integer calculation gives
$$
2^{-s}+3^{-s}>1,\qquad
\frac{41}{10}\left(6^{-s}+\sum_{w\ \mathrm{kept}}(27A_w)^{-s}\right)<1.
$$
The first inequality permits the equal-slope distinct-orbit growth argument from the preceding proof with this choice of $s$. In detail, for length $l$ the $\binom lj$ words of slope $A=2^j3^{l-j}$ give distinct values at 1 of size at most $2A$. A uniform bound $K(X)\le C X^s$ would imply $(2^{-s}+3^{-s})^l\le C2^s(l+1)$, an impossibility.

If eventually $a(j)\le4.1j$, the next endpoint after $X$ has rank $a(U(X)+1)>K(X)$, giving $K(X)\le4.1 U(X)+C_0$ for all $X$. In the covering inequality all operators use divisors greater than one. The strict contraction just proved gives $K(X)\le C X^s$ by strong induction. Indeed the additive constant is absorbed by the positive slack times $C X^s$ for every $X\ge1$ when $C$ is sufficiently large, and $K(0)=0$. This contradicts the growth argument.

## Reproducing the finite inequality

Run the following commands in the directory containing the certificate.

```sh
c++ -O2 -std=c++17 suffixes.cpp -o suffixes
./suffixes > counts.txt
python3 check.py counts.txt
```

The queue in the C++ program constructs $O$ by closure under both generators. An element $v\in O$ gives solutions to $27h+4\equiv v\pmod M$ just when $v\equiv4\pmod{27}$. Taking $0\le v<M$, all solutions have the form $h=(v-4)/27+kM/27$, $0\le k<27$. Modulo $g$, the corresponding residues $8h+1$ repeat with period $g/\gcd(g,Q/27)$ in $k$. This period divides 27 because $g\mid Q$. The bit array stores only residues congruent to 1 modulo $\gcd(g,8)$.

All $2^{36}$ words arise uniquely as an outer and an inner length-18 word. At given slopes $a,c$ their combined intercept is $ab_i+b_o$. The frequency tables for $ab_i$ and $b_o$ modulo $g$ give exactly the number of admissible combined intercepts, counting every ordered pair with its multiplicity. The program outputs the 37 counts by number of doubling letters. All slopes and terms used to form intercepts are at most $3^{36}<2^{58}$ and the total word multiplicity is $2^{36}$, within the unsigned 64-bit arithmetic used. The queue stores residues below $M<2^{32}$.

The Python checker uses rational endpoints with denominator $10^8$. Raising to the 33rd power certifies the intervals $0.57919506<2^{-s}<0.57919507$ and $0.42081022<3^{-s}<0.42081023$. It checks both strict inequalities above with exact integer arithmetic.
