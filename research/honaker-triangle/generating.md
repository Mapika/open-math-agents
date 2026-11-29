# An exact generating function for the Honaker lower bound

Mike Keith’s sequence $L(n)$, A047873, is a lower bound on the minimum equal row sum in the Honaker triangle problem. Colin Barker gave an empirical generating function for $L$ in 2013. We prove that formula and identify an exact maximizing index for every $n$. [Keith’s entry and Barker’s formula](https://oeis.org/A047873) · [Triangle problem](https://oeis.org/A047837).

Write $t(k)=k(k+1)/2$. For $n\ge2$, Keith’s definition takes the maximum of $\lceil t(s)/m\rceil$ over $2\le m\le n$, where $m$ counts the longest rows and $s=m(2n+1-m)/2$ counts their entries. The initial term is $L(1)=1$. Fix $u=2n+1$ and put $G(m)=m(u-m)^2+2(u-m)$. Then $t(s)/m=G(m)/8$. For $1\le m<n$,
$$
G(m+1)-G(m)=(2n-m)(2n-3m)-m-2 .
$$
When $3m<2n$, both $2n-3m\ge1$ and $2n-m\ge m+2$, making the difference nonnegative. When $3m\ge2n$ it is strictly negative. Thus $M=\lceil 2n/3\rceil$ attains the maximum, and $L(n)=\lceil G(M)/8\rceil$. This also gives the correct initial term at $n=1$.

For a compact coefficient calculation, set $n=12q+r$ with $1\le r\le12$. Increasing $q$ by one increases $M$ by eight and $u-M$ by sixteen, leaving $G(M)$ unchanged modulo eight. Therefore, for fixed $r$, $L(12q+r)$ is an exact cubic polynomial in $q$. Its Newton coefficients $b_{r,j}$, meaning $L(12q+r)=\sum_{j=0}^3 b_{r,j}\binom{q}{j}$, are the successive forward differences at $q=0$ of the closed formula above.

| $r$ | $b_{r,0}$ | $b_{r,1}$ | $b_{r,2}$ | $b_{r,3}$ |
|---:|---:|---:|---:|---:|
| 1 | 1 | 368 | 1728 | 1536 |
| 2 | 3 | 453 | 1856 | 1536 |
| 3 | 8 | 549 | 1984 | 1536 |
| 4 | 15 | 656 | 2112 | 1536 |
| 5 | 27 | 773 | 2240 | 1536 |
| 6 | 43 | 901 | 2368 | 1536 |
| 7 | 65 | 1040 | 2496 | 1536 |
| 8 | 94 | 1189 | 2624 | 1536 |
| 9 | 130 | 1349 | 2752 | 1536 |
| 10 | 175 | 1520 | 2880 | 1536 |
| 11 | 229 | 1701 | 3008 | 1536 |
| 12 | 294 | 1893 | 3136 | 1536 |

With $y=x^{12}$ and $\sum_{q\ge0}\binom qj y^q=y^j/(1-y)^{j+1}$, this gives
$$
\sum_{n\ge1}L(n)x^n=
\sum_{r=1}^{12}\sum_{j=0}^3\frac{b_{r,j}x^ry^j}{(1-y)^{j+1}}
=\frac{P(x)}{(1-x)^4(x^2-x+1)(x^2+1)(x^2+x+1)^2(x^4-x^2+1)},
$$
where
$$
P(x)=x+3x^3-2x^4+6x^5-5x^6+9x^7-7x^8+10x^9-7x^{10}
+9x^{11}-5x^{12}+5x^{13}-3x^{14}+3x^{15}-x^{16}.
$$
The last equality follows by multiplying through by the two polynomial denominators. This proves Barker’s formula for every coefficient. The conjecture that the lower bound is attained by a triangle for every $n$ remains open.
