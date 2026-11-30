# Boyd’s coefficients bound the actual orbit from above

For the floor orbit $a_n$ with starters $6,31$ and Boyd's integer coefficients $c_n$, one has **$a_n\le c_n$ for every $n$**. In the notation of the [order dichotomy](gap.md), $L\le\gamma$. Unless Boyd's formula is exact, both inequalities are strict after the first discrepancy (with $L<\gamma$ for the limits). In particular the full formula is equivalent to log-concavity of its proposed coefficients throughout the still-unchecked windows.

Use the same outer roots and sectors as in the dichotomy. The centered difference $d_n=2\gamma c_n-\gamma^2c_{n-1}-c_{n+1}$ has uniform absolute value below $3/4$ whenever $n\ge2M$. In the residue estimate of the companion paper, take the coefficient of degree $n+1$ of $-(1-\gamma z)^2A_*/D_*$. The polynomial part has degree at most one. A root now contributes at most $|1-\gamma z|^2|1+z|/((M-1200)|B(z)|^3)$. For a sector whose midpoint cosine lies in $[c_-,c_+]$ after including the angular uncertainty, write $t=5.17b$ with $b=1+10^{-6}$. The first factor in the numerator is at most $1+t^2-2\min(5c_-,tc_-)$ and the square of the remaining factor is at most $1+b^2+2\max(c_+,bc_+)$. The rational calculation in majorant.py implements these inequalities, including $0.001$ of cosine slack for the sector width and label error. It returns an upper bound of $0.66185$ after rounding upward.

If equality of the sequences ever breaks, take its first failing output $n+1$, beyond the certified prefix. At that step the difference $c_n^2/c_{n-1}-c_{n+1}$ is in $(-1,1)$, since it is $d_n+(c_n-\gamma c_{n-1})^2/c_{n-1}$, the companion bound gives $|c_n-\gamma c_{n-1}|<1/2$, and the matched denominator is at least 6. Hence $a_{n+1}=c_{n+1}-1$. The physical ratio after this step is strictly below $\gamma$ by $|c_{n+1}-\gamma c_n|<1/2$, so the physical decreasing ratios have limit $L<\gamma$. At every later step with $c_j-a_j\ge1$ we have
$$
 c_{j+1}-a_{j+1}>\gamma c_j-\tfrac12-La_j-\tfrac14
 >\gamma(c_j-a_j)-\tfrac34>1.
$$
This proves the upper bound. Conversely if the candidate is log-concave at every unchecked window, the first failure is impossible, since failure requires $c_n^2<c_{n-1}c_{n+1}$. Positivity of candidate coefficients throughout follows also from $D_*=(1-z^2)(1-zS(z^2))$ and $A_*=(1+z)+(1-z^2)S(z^2)$ with $S(y)=\sum_{e\in E\cup\{M\}}(1+y+\cdots+y^{e/2-1})$.
