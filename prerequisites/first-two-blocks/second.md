# The order lower bound reaches Boyd's conjectured 6,852,224

For the floor Pisot sequence starting at 6,31, **no rational linear recurrence of order below 6,852,224 holds from its first window**. The first 13,704,449 terms, indexed from 0 through $2M$ with $M=6,852,224$, agree with Boyd's proposed generating function. Consequently a recurrence of order $M$ from the beginning, if one exists, must give exactly Boyd's formula. Its validity for the entire prescribed orbit is open. The bound for recurrences starting arbitrarily late remains 4,680,001. [Boyd's 2016 conjecture](https://oeis.org/A275904) · [First correction and arbitrary-onset bound](order.md)

Use the notation and certified first correction in the companion note. Put $B=A/D$, $B_*=(A-x^M)/(D+x^{M+1})$ and $H=(1+x)/D^2$. Expansion in the correction monomial gives
$$
B_*(x)=B(x)-x^M H(x)+O(x^{2M+1}).
$$
Thus the coefficients $b^*_j$ of $B_*$ through $2M$ are exactly $b_j-h_{j-M}$, where $h_j=[x^j]H$ and negative coefficients are zero. The first note proves agreement with the actual orbit through $M$, including the downward correction at $M$.

Boyd supplied both the exponent and the candidate formula in 2016. Earlier that year R. J. Mathar reported that a shorter recurrence first fails at index 22 and that the strict and floor versions of this orbit agreed through index 18,000. [Mathar’s OEIS comments](https://oeis.org/A022034)

## The second coefficient calculation

Define $G(x)=(1+x)/R(x)^2=\sum G_jx^j$. The second integer certificate proves
$$
 2^{-76}<r^sG_s<3.01\quad(1\le s\le M),\qquad 0<G_s<0.8 .
$$
Here $G_0=1$, and $G_M<0.1$. To check the certificate, first compute the coefficients of $1/R(rz)$ and then those of $G(rz)=(1+rz)/R(rz)^2$. The C code applies the same stable filter twice, with signed arbitrary-precision integer dot products and a single truncation per output sum. Each supplied weight and the value of $r$ are within $1/S'$ of their exact value, $S'=2^{160}$. All computed coefficients have magnitude below 3. A residual in either filter has magnitude below $3500/S'$, including the extra rounded $r$ in the second right-hand side. With $K=80000$ from the first note, truncation through index $M$ and Parseval bound the first error in $\ell^2$ by $K\sqrt{M+1}\,3500/S'$. The second error is at most that quantity times $1+(1+r)K$, below $10^{-29}$. Indeed the first error enters the second right-hand side through $1+rz$. Only earlier coefficients affect each step. The integer sweep checks the scaled lower bound $2^{-75}$ for every positive index and an unscaled upper bound $3/4$ before 3000 by computing a lower bound for $r^s$ with downward integer rounding. At later indices $r^{3000}>5$, giving the asserted unscaled upper bound. These bounds allow cancellation in the first few thousand coefficients, including values below $10^{-20}$.

## Transferring the signs to the floor orbit

On $|z|=r$, the generating function $(A/R-6)/z$ of $w_j=b_{j+1}-q b_j$ is bounded by $1.1\cdot10^6$ since $|A|\le6+r+\sum_{e\in E}r^e<13$. Cauchy's bound gives $|w_j|\le1.1\cdot10^6 r^{-j}$ for all $j$. For $j<M$, the first sweep also gives $|w_j|<1.1$. Together these imply $|w_j|<1.1$ at every index and $|w_j|<0.1$ for $j\ge M-1$. Iterating $b_{j+1}=q b_j+w_j$ gives $b_j>(6-1.1/(q-1))q^j>5.5q^j$.

For $M\le n\le2M-1$, set $k=n-M$ and $s=k+1$. The centered second difference of the corrected coefficients is
$$
2q b^*_n-q^2b^*_{n-1}-b^*_{n+1}
=2q b_n-q^2 b_{n-1}-b_{n+1}+G_s .
$$
Indeed $G=(1-qx)^2H$. Multiplying the old second difference $q w_{n-1}-w_n$ by $r^s$ bounds its magnitude by $8\cdot10^6r^{2-M}<2^{-90}$. The new centered difference is therefore strictly positive at every such index and at most $G_s+2^{-90}$.

For the other term in the floor error, the coefficients $J_j=h_j-qh_{j-1}$ satisfy $\sum J_j x^j=G(x)/(1-qx)$. For $0\le j\le M$, the bound on $G$ gives $|J_j|<1.2q^j$ because $1+0.8/(q-1)<1.2$. Another summation gives $|h_j|<1.2(j+1)q^j$. Consequently $b^*_{n-1}>5q^{n-1}$ throughout the block, since $1.2(M+1)q^{-M}<0.5$. Also
$|b^*_n-q b^*_{n-1}|\le |w_{n-1}|+|J_k|<1.4q^k$.
The square correction $(b^*_n-qb^*_{n-1})^2/b^*_{n-1}$ is less than $0.4 q^{s-M}$. If $s<M$ this is below $0.08$, while the centered difference is at most $0.8+2^{-90}$. If $s=M$ the square term is below $0.4$ and the centered difference is at most $0.1+2^{-90}$. Adding the two terms therefore puts $(b^*_n)^2/b^*_{n-1}-b^*_{n+1}$ strictly between 0 and 1 throughout. Induction proves the claimed agreement through index $2M$.

## The recurrence obstruction

The reduced numerator and denominator of $B_*$ have degrees $M-1$ and $M$, respectively. Their cancellation is exactly $\gcd(A-x^M,1+x)=1+x$, as in the first note. Suppose any rational recurrence of order $d\le M$ holds from its first window on the actual orbit. Its generating function is $U/V$ with $\deg U<d$, $\deg V\le d$ and $V(0)=1$. Cross-multiplying with the reduced $B_*$ yields a polynomial of degree at most $2M-1$. Its coefficients through degree $2M$ vanish by the two verified blocks. It vanishes identically, forcing $U/V=B_*$ and $d=M$.

The lower bound concerns recurrences that apply from the initial window. The [companion proof](order.md) treats arbitrary onset and the eventual behavior of the candidate coefficients.

## Reproduction

Run the four checks in the companion note. In the same directory run the following with GMP development headers and library installed.

```sh
python3 impulse_constants.py
cc -O3 second.c -lgmp -o second
./second
python3 second_bounds.py
```
