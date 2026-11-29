# A local limit for the Cloitre–Hanna Möbius polynomials

Let $M_1(z)=1$ and $M_n(z)=1+z\sum_{m<n}\lfloor n/m\rfloor M_m(z)$, with the sum over positive $m$. Write $b_{n,j}=[z^j]M_n(z)$. For every real $u$ and every sequence of integers $j_n$ with $(2j_n-n)/\sqrt n\to u$,
$$
 \frac{b_{n,j_n}}{M_n(1)}\sqrt{\frac{\pi n}{2}}\ \longrightarrow\ e^{-u^2/2}.
$$
The central index $j_n=\lfloor(n-1)/2\rfloor$ gives the conjecture of Benoit Cloitre and Paul D. Hanna in A077602. The exceptional source values at $n=2,4$ have no effect on the limit. Their sequences give the total-row and central-coefficient constants numerically, with a higher-precision central constant supplied by Václav Kotěšovec. [A077602](https://oeis.org/A077602) · [Coefficient recurrence A074586](https://oeis.org/A074586) · [Row sums A074587](https://oeis.org/A074587) · [Central coefficients A077596](https://oeis.org/A077596).

Define $E_1(z)=1$ and, for $m\ge2$, $E_m(z)=z\sum_{d\mid m,\;1\le d<m}M_d(z)$. Subtracting two successive defining recurrences gives $M_m=(1+z)M_{m-1}+E_m$ for $m\ge2$, including $m=2$. Consequently
$$
 M_n(z)=\sum_{m=1}^n (1+z)^{n-m}E_m(z).
$$
All coefficients are nonnegative. We claim $M_n(1)\le 3^n$ for every $n$. The cases $1,2,3$ follow directly. Inductively $E_n(1)\le \sum_{d=1}^{\lfloor n/2\rfloor}3^d < 3^{\lfloor n/2\rfloor+1}\le3^{n-1}$ for $n\ge4$, so $M_n(1)\le2\cdot3^{n-1}+3^{n-1}$. In particular $E_m(1)\ll3^{m/2}$. The constant
$$
 C=\sum_{m\ge1}\frac{E_m(1)}{2^m}
$$
is finite and positive, and the polynomial identity gives $M_n(1)/2^n\to C$.

Use the symmetric binomial masses $B_L(r)=2^{-L}\binom Lr$, interpreted as zero outside $0\le r\le L$. Stirling's formula gives $B_L(r)\sqrt{\pi L/2}\to e^{-u^2/2}$ whenever $(2r-L)/\sqrt L\to u$, and $\sup_r B_L(r)\ll (L+1)^{-1/2}$ for all $L\ge0$. To see the first assertion, put $v=(2r-L)/L$. The exponent from Stirling is $-L((1+v)\log(1+v)+(1-v)\log(1-v))/2=-Lv^2/2+O(Lv^4)$, and its multiplicative prefactor is asymptotic to $\sqrt{2/(\pi L)}$. The uniform bound follows by unimodality and Stirling at the central coefficient.

Taking coefficients in the expansion of $M_n$, the contribution of $m$ to $2^{-n}b_{n,j_n}\sqrt{\pi n/2}$ is
$$
 2^{-m}\sum_i[z^i]E_m(z)\sqrt{\pi n/2}\,B_{n-m}(j_n-i)
$$
for $m\le n$, and is zero otherwise. For fixed $m,i$, the standardized displacement still tends to $u$ as $n\to\infty$, since $m,i$ are constant. Each displayed contribution thus tends to $2^{-m}E_m(1)e^{-u^2/2}$. For every $1\le m\le n$,
$$
 \frac{n}{n-m+1}\le m,
$$
because $(m-1)(n-m)\ge0$. Hence its absolute value is bounded by a constant times $\sqrt m\,2^{-m}E_m(1)$, summable uniformly in $n$. Dominated convergence gives the limit $C e^{-u^2/2}$ for the scaled coefficient. Dividing by $M_n(1)/2^n\to C>0$ proves the claim.

The same equivalent holds for the actual largest coefficient, as the wording of A077602 also suggests. For every index, bound each binomial mass in the expansion by the corresponding central binomial mass for $n-m$. With the same summable majorant, their scaled weighted sum tends to $C$. This proves the required upper bound uniformly in the index. The central term itself attains the matching asymptotic lower bound.
