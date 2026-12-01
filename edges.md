# The final boundary residue

Write $W(d)=-\sum_{k\ge0}k!d^{-k-1}$. This is a formal series in $d^{-1}$. For a positive order of $d^{-1}$ in $s$, substitution is defined coefficient by coefficient. It satisfies
$$
\partial_d W(d)=-W(d)-1/d.
$$
Write $E_3,\ldots,E_{10}$ for the rational one-form coefficients of the [bulk elimination](bulk.md), with the factor $dq$ implicit. For $R(z)=z(z+1)/(z-1)$ their associated boundary states are $W(R(q/s)),W(R(-q/s)),W(q^2/s^2),W(d_*),W(R(1/(qs))),W(R(-1/(qs))),W(1/(q^2s^2))$, and $1$, in that order. Here $d_*=(s^2-1)/(s^2(s^2+1))$.

The [exact checker](edges.py) verifies $E_j(q)=q^{-2}E_{j+4}(1/q)$ for $j=3,4,5$. In the chamber for extracting a $q$-residue after expanding in $s$, inversion thus gives equal contributions from each of these pairs. This also follows by matching coefficients of $q^{-1}$ under inversion of a Laurent polynomial one-form with the coefficient factor $q^{-2}$. The final rational weights have only poles of nonzero $s$-valuation, together with $0$ and $\infty$, so their individual Laurent coefficients in $s$ are Laurent polynomials in $q$.

Put $\Delta=1-6s^2+s^4$ and let $r=\sqrt\Delta$ have constant coefficient one. Define
$$
 C_\sigma(q)=q^2-2\sigma sq-s^2,\qquad
 M_\sigma(q)=\sigma s q^2+(s^2-1)q+\sigma s,\qquad
 \lambda_{L,S}=(1-s^2\mathbin{\pm}r)/(2s).
$$
For $M_\sigma$ the large root is $\sigma\lambda_L$ of valuation $-1$ and the small one is $\sigma\lambda_S$ of valuation $1$. The roots of $C_\sigma$ are $s(\sigma\pm\sqrt2)$ and both are small. The reciprocal quadratic factors $q^2s^2-2\sigma qs-1$ have two large roots.

For a rational function of $q$ and $s$ whose nonzero poles have nonzero $s$-valuation, expand first at $s=0$ and take $[q^{-1}]$. Partial fractions in $q$ over the Puiseux field give the sum of the ordinary residues at all small poles including zero. Equivalently this is the negative sum of all finite large residues and the residue at infinity. For a small pole $z$, expand $(q-z)^{-1}$ in $z/q$; for a large pole use $q/z$. The polynomial part gives no residue. This proof includes all higher-order poles by differentiation or the binomial series.

First replace $W$ by its polynomial truncation $W_N(d)=-\sum_{k=0}^N k!/d^{k+1}$. For states 3, 4 and 5, use the negative sum of the **outside** residues. All new finite poles from $W_N$ have $d=0$ and are small. At a large finite pole $z$ of $E_j$, the valuation of $1/d(z)$ in $s$ is 2. Thus each of the finitely many $q$-jets needed for the residue stabilizes coefficientwise in $s$ as $N$ increases. More explicitly, a fixed jet of $d^{-k-1}$ at $z$ is a finite sum of $d(z)^{-k-1-h}$ times products of derivatives of $d$ at $z$, with $h$ at most the jet order. The latter factors can cost only a fixed valuation independent of $k$. At infinity, use $t=1/q$. Each of the three inverse parameters has positive $t$-order, so only finitely many terms of $W$ enter the residue at infinity. At fixed $q$ the left-hand side also converges $s$-adically because $1/d$ has positive $s$-valuation. These observations justify passing from the rational residue identities to the factorial series. The $q$-independent argument $d_*$ can simply be factored out.

The $q$-dependent denominator factors, up to coefficients in $\mathbb Q(s)$, are as follows. In the first row take $\sigma=1$ for $E_3$, $\sigma=-1$ for $E_4$.

| Weight | Factors including multiplicities |
| --- | --- |
| $E_3,E_4$ | $q^9(q-\sigma s)^9 C_\sigma^5 M_\sigma^5(1+\sigma qs)^3$ |
| $E_5$ | $q^9 C_+^5 C_-^5$ |
| $E_6$ | $q^9\prod_{\sigma=\pm1}(q-\sigma s)^3(qs-\sigma)^3$ |
| $E_{10}$ | $q^9\prod_{\sigma=\pm1}(q-\sigma s)^8(qs-\sigma)^8 C_\sigma^4 M_\sigma^4 (q^2s^2-2\sigma qs-1)^4$ |

The checker verifies every denominator by exact divisions and tests that the remaining factor is independent of $q$. Consequently the only finite large poles for each of $E_3,E_4$ are $-\sigma/s$ and $\sigma\lambda_L$. State 5 has no finite large pole. At these first two poles the parameter $R(\sigma q/s)$ equals $d_*$ and $1/s^2$, respectively. For $E_6,E_{10}$ take the inside residues. Besides $0$ and $\pm s$, the corner $E_{10}$ has the four roots of the two $C_\sigma$ and the two small roots of the $M_\sigma$ inside.

All the required finite jets can be evaluated over $\mathbb Q(s,\sqrt\Delta)$ or $\mathbb Q(s,\sqrt2)$. At a pole $z$ of order $e$, factor the denominator as $P^e T$. Expand the numerator and $T$ at $q=z$, and divide by the Taylor series of $T(z+h)(P(z+h)/h)^e$ through degree $e-1$. The result gives the principal part of the one-form. For the edge state use the Taylor expansion of
$$
 W(d_0+t)=\sum_{k\ge0}(a_k W(d_0)+b_k)t^k,\qquad
 a_0=1,\quad b_0=0,\quad a_{k+1}=-a_k/(k+1),\quad
 b_{k+1}=(-b_k+(-1)^{k+1}d_0^{-k-1})/(k+1).
$$
Here $d_0=d(z)$ and $t=d(z+h)-d_0$. Multiplying the jets gives both scalar coefficients of each residue. For a conjugate pair of small $C_\sigma$ roots, adding the two is the field trace. At infinity, applying $dq=-dt/t^2$ supplies the residue sign and $W$ is truncated at its required $t$-order.

The coefficient of $W(1/s^2)$ is exactly zero at each mixed large pole. After adding $E_6$'s inside contribution and subtracting the finite large contributions of the paired edges, the coefficient of $W(d_*)$ is exactly zero. The $\sqrt\Delta$ contributions from the mixed roots also cancel. After including the three doubled residues at infinity, the remaining scalar is a polynomial in $s$ of degree 80. Its constant coefficient is $-576$ and its value at one is $-824633720832$. The polynomial-degree test in the checker uses exact division in $\mathbb Z[s]$.

It follows that $[s^{82+n}]L A(s)=0$ for every $n\ge1$. The definition $L=\sum_j s^{82-j}Q_j(\theta-j)$ gives exactly $\sum_{j=0}^{82}Q_j(n)a(n+j)=0$ at these coefficients. This step uses no values of $a(n)$ from Matsuo's table or from a conjectured recurrence.
