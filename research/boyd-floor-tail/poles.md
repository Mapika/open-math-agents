# A trillion-scale upper endpoint for Boyd’s finite floor test

For Boyd's proposed generating function $F=A/D$ of the floor Pisot orbit starting at $6,31$, the coefficients $c_n=[z^n]F(z)$ obey
$$
  c_{n+2}=\left\lfloor c_{n+1}^2/c_n\right\rfloor
  \quad\text{for all } n\ge5{,}500{,}000{,}000{,}000 .
$$
Here $M=6852224$, $E=\{2,4,22,1130\}$, $A=6+z-z^M-\sum_{e\in E}z^e$ and $D=1+z-zA$. The prescribed initial pair is already verified to produce the candidate through index $2M$. Only the intervening finite range is left by this upper-end estimate. [Boyd's conjecture](https://oeis.org/A275904) · [Initial two blocks](https://github.com/Mapika/open-math-agents/blob/a6b4776234dac88a6d7cb98e7fc77e46f5407261/research/boyd-floor-order/second.md)

Write $H(z)=D(z)/z=z^{-1}-5-z+\sum_{e\in E}z^e+z^M$. The sole root inside the unit disk is $1/q$, with $5<q<6$. On the unit circle the only roots are $\pm1$, both simple. For completeness, multiply the five positive monomials in $H$ by a factor $b\in[0,1)$: the real part on the unit circle is strictly negative. The polynomial $zH(z)$ keeps the unique interior zero count of $1-5z-z^2$. Interior zeros at the limit $b=1$ persist with multiplicity nearby, and the change of sign between $1/6$ and $1/5$ supplies one. At the unit boundary equality in the real-part bound requires $z^2=1$. The pole $-1$ cancels and the pole at $1$ contributes $-B$, where $B=2/(M+1156)$.

## Classifying the poles near the circle

Represent $z=\eta\exp(v)$, with $\eta=1$ or $-1$, $v=\sigma+it$, $|t|\le\pi/2$. Suppose $0\le\sigma\le2\cdot10^{-11}$ and $|H(z)|<10^{-8}$. On the unit circle $-\Re H=\sum_{e\in E\cup\{M\}}(1-\cos(et))$. Moving radially to $z$ increases the real part by at most
$$
 e^\sigma-e^{-\sigma}+\sum_{e\in E\cup\{M\}}(e^{e\sigma}-1)<0.000138.
$$
This follows from $e^x-1\le x/(1-x)$ for $0\le x<1$. Thus each individual cosine deficit is less than $0.000139$. The deficit of $e=2$, using monotonicity on $[0,\pi]$, first gives $|t|<0.01$. The $e=22$ term then gives $|t|<1/1130$. Finally the $e=1130$ term gives $|t|<1.6\cdot10^{-5}$. For these bounds use $1-\cos x\ge11x^2/24$ on $[0,1]$.

On $|v|\le2\cdot10^{-5}$ let
$$
 P_\eta(v)=5+\eta(e^v-e^{-v})-\sum_{e\in E}e^{ev},\qquad \phi_\eta(v)=\log P_\eta(v),
$$
with $\phi_\eta(0)=0$. Then $H(z)=e^{Mv}-P_\eta(v)$ and $|\phi_\eta'|<1250$ on this disk. Indeed $|P_\eta'|\le 2\exp(2\cdot10^{-5})+\sum e\exp(2e\cdot10^{-5})<1190$, hence $|P_\eta-1|\le0.0238$ and the specified logarithm is analytic.

For every point satisfying the small-$H$ condition there is an integer $|k|\le18$ with
$$
  |Mv-\phi_\eta(v)-2\pi i k|<2\cdot10^{-8}.
$$
This follows by taking the logarithm near 1 of $e^{Mv}/P_\eta(v)$ and using $|t|<1.6\cdot10^{-5}$. For $|k|\le18$ the map $v\mapsto(2\pi ik+\phi_\eta(v))/M$ contracts the closed disk of radius $10^{-8}$ about $2\pi i k/M$ into itself. Its contraction constant is below $1250/M$. Consequently it has just one fixed point $v_{\eta,k}$ there. Every point satisfying the previous inequality lies within $2\cdot10^{-8}/(M-1250)$ of that fixed point, by the Lipschitz bound on the larger disk. All relevant roots are thus accounted for. The fixed point for $k=0$ is 0 for each $\eta$.

These facts also provide an outer contour with a uniform lower bound. Choose $\sigma_0$ in $[1.5,2]\cdot10^{-11}$ outside the closed intervals of radius $2\cdot10^{-14}$ about $\Re v_{\eta,k}$ for the 74 pairs $(\eta,k)$. The total forbidden length is smaller than the interval length. On $|z|=\exp(\sigma_0)$ the small-$H$ condition would place $\sigma_0$ within $2\cdot10^{-8}/(M-1250)<2\cdot10^{-14}$ of a forbidden center. Hence $|H|\ge10^{-8}$ there.

## A Gaussian bound on the residues

For a fixed point corresponding to a root with $0\le\sigma\le\sigma_0$ and $k\ne0$, one has
$$
 \sigma>1.5\cdot10^{-13} k^2 .
$$
In fact, for real $|t|\le2\cdot10^{-5}$ we have $\Re P_\eta(it)\ge1+0.499(1130t)^2$ and $|\Im P_\eta(it)|\ge1155|t|$. The latter follows from $\sin x/x\ge1-x^2/6$ for $|x|\le0.023$, with $\sum e=1158$. Therefore $|P_\eta(it)|^2\ge1+2600000t^2$, and the logarithm bound $\log(1+x)\ge x/(1+x)$ gives $\Re\phi_\eta(it)\ge1290000t^2$. The root equation and the derivative bound now give $(M+1250)\sigma\ge1290000t^2$. Also $M|t|\ge2\pi|k|-0.025>6.25|k|$, which gives the estimate.

Write the contribution of a simple pole at $z$ to $c_n$ as $a_z z^{-n}$. Here $a_z=-A(z)/(zD'(z))$ and $A(z)=1+1/z$ at a root. Furthermore $D'(z)=Me^{Mv}-P_\eta'(v)$ at such a root. Thus $|D'(z)|\ge(M-1250)|P_\eta(v)|\ge M-1250$. For $\eta=1$ we have $|1+1/z|\le2$ and $|q-1/z|\le q-1+0.00003$; for $\eta=-1$ we have $|1+1/z|<0.00003$ and $|q-1/z|\le7$. In particular all these roots are simple. For each fixed nonzero $k$, the sum $\sum_\eta |a_z|\,|q-1/z|^2$, is at most $1.002B(q-1)^2$ over roots in the chosen contour.

By the residue theorem $c_n$ is the sum of the contributions from $1/q$, $1$, and the preceding nearby poles, plus the outer contour integral. As $|A|<13$, this integral has modulus at most $1.3\cdot10^9 e^{-n\sigma_0}<10^{-23}$ for the stated range of $n$. The centered second difference $2q c_{n+1}-q^2c_n-c_{n+2}$ cancels the $1/q$ contribution and receives $\Delta=B(q-1)^2$ from 1. Its other pole contributions have absolute sum at most
$$
  2.004\Delta\sum_{k\ge1}\exp(-0.825 k^2)<0.97\Delta .
$$
The last inequality follows by evaluating the first three terms with rational upper bounds and using a geometric tail; the companion checker supplies explicit bounds. The centered difference is therefore strictly positive and below $2\Delta+49\cdot10^{-23}<10^{-4}$. The first difference $c_{n+1}-qc_n$ also cancels the interior pole. Each remaining pole has $|q-1/z|\ge q-1>4$, so each first-difference contribution is at most a quarter of its absolute second-difference bound. The constant pole contributes $B(q-1)$. Hence $|c_{n+1}-q c_n|<10^{-4}$ as well.

Finally $c_n\ge1$. With $S(y)=\sum_{e\in E\cup\{M\}}(1+y+\cdots+y^{e/2-1})$, simple factorization gives $F=(1/(1-z)+S(z^2))/(1-z S(z^2))$. The exact floor defect is the centered second difference plus $(c_{n+1}-q c_n)^2/c_n$, and thus lies strictly between 0 and 1 throughout this range.
