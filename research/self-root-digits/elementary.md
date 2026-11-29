# An elementary large-denominator estimate for Nasr's decimal roots

For each integer $n\ge10^9$ and every integer $p$,
$$
 |p/n-\log 10|\ge2^{-n}.
$$
Consequently $|n\log 10-p|>9n^2/10^n$ throughout this range. Combined with the independently verified finite separation, this proves the estimate used in the two formulas of [A334168](https://oeis.org/A334168).

The linear forms below are classical type-I Hermite–Padé approximants for the three functions $1,e^x,e^{2x}$, with degree patterns $(m,m-1,m-1)$ and its permutations. Paul Sablonnière developed the divided-difference construction at repeated integer nodes. We use that construction with explicit bounds tailored to this decimal problem. Much stronger general transcendence measures are known. [Sablonnière, divided differences (2003)](https://doi.org/10.1023/A:1025557231329) · [Driver, nondiagonal approximants (1995)](https://doi.org/10.1016/0377-0427(95)00106-9) · [Wielonsky, diagonal approximants (1997)](https://www.i2m.univ-amu.fr/perso/franck.wielonsky/8.pdf) · [Waldschmidt, 2000, equation (2)](https://publi.math.unideb.hu/paper/613/download/10_5486_PMD_2000_2324.pdf).

## Divided differences

Choose $r$ so that $4^r\le n<4^{r+1}$, and set $m=256\cdot2^r$. In particular $r\ge14$. For each $i=0,1,2$, give each of the nodes $0,1,2$ multiplicity $m$, then add one copy of $i$. Write $D_i$ for the order-$3m$ divided difference at these sorted nodes. A jet at node $j$ records the derivatives divided by $h!$. A list consisting only of $h+1$ copies of $j$ gives the jet of order $h$ at $j$. For a mixed list, subtract the difference obtained by deleting its last element from that obtained by deleting its first element, and divide by the last node minus the first. These divisors are always 1 or 2.

If the input jets change by at most $B$ on the required nodes and orders, the divided difference changes by at most $2^{3m}B$. This follows by induction down the recursion. Also, an order-$d$ divided difference of any polynomial of degree below $d$ vanishes. More generally it is the leading coefficient of the degree-at-most-$d$ polynomial interpolating the prescribed normalized derivatives. This is Newton interpolation with repeated nodes: the two lower-degree interpolants agree on the common sublist, and multiplying each by the linear factor for the missing extreme node and subtracting produces the enlarged interpolant after division by the difference of the extreme nodes. On a single repeated node the Taylor polynomial gives the assertion directly.

Write $x=p/n$. It suffices to consider $0\le x\le3$: outside this interval the distance to $\log10\in(2,5/2)$ exceeds $1/2$. Consider two arrays of jets,
$$
 V_{jh}=10^j\frac{x^h}{h!},\qquad E_{jh}=e^{jx}\frac{x^h}{h!}.
$$
At least one $D_i(V)$ is nonzero for $x\ne0$. Indeed interpolate the jets at the three base nodes through order $m-1$ by a polynomial $Q$ of degree at most $3m-1$. If all three enlarged leading coefficients vanished, each enlarged interpolant would have that same degree and agree with $Q$ on the base data. Uniqueness forces them all to equal $Q$. Hence $Q$ agrees also with all order-$m$ jets. The derivatives of $Q'-xQ$ of orders $0$ through $m-1$ now vanish at all three nodes; the degree bound forces $Q'-xQ=0$. A nonzero polynomial cannot obey this identity for $x\ne0$, whereas $Q(0)=1$. The excluded case $x=0$ already satisfies the desired estimate.

The positive integer $S=2^{3m}m!n^m$ clears the denominators in every $D_i(V)$. At each leaf of order $h\le m$, the product $m!n^m V_{jh}=10^jp^h n^{m-h}(m!/h!)$ is an integer. Each step of the divided-difference recursion costs at most one additional factor of 2 in a common denominator, and every path has at most $3m$ steps. Choose a nonzero row. Then $|S D_i(V)|\ge1$.

## Two error estimates

For real $z$ use the polynomial
$$
 T(z)=e^x\sum_{k=0}^{3m-1}\frac{x^k(z-1)^k}{k!}.
$$
At each node $j$ and each required order $h\le m$, the normalized Taylor derivative of $T$ differs from $E_{jh}$ by at most
$$
 \frac{e^6 3^{3m}}{h!(3m-h)!}\le\frac{512\cdot 2^{3m}3^{3m}}{(3m)!}.
$$
Indeed the normalized derivative reduces to the exponential partial sum of order $3m-h-1$ at $(j-1)x$, multiplied by $e^x x^h/h!$. Its absolute tail is bounded by $e^{|(j-1)x|}|(j-1)x|^{3m-h}/(3m-h)!$, by the exponential series. Here $|j-1|\le1$ and $e^6<512$. Since $D_i(T)=0$, the recursion bound and $(3m)!\ge m!m^{2m}$ give
$$
 |S D_i(E)|\le512(13824 n/m^2)^m
 <512(27/32)^m<1/2 .
$$
The first strict inequality uses $n<4^{r+1}$; the last follows from $(27/32)^8<1/2$ and $m\ge88$.

For $0\le x\le3$, put $\delta=|x-\log10|$. The mean-value theorem applied to $e^{ju}$ on $[0,3]$ gives $|e^{jx}-10^j|\le2e^6\delta$. Also $x^h/h!\le e^3<32$. Thus each jet difference has absolute value at most $2^{15}\delta$ and
$$
 1\le |S D_i(V)| < 1/2+ S 2^{3m+15}\delta.
$$
The estimate $m!\le m^m$ yields $S\le2^{(3r+13)m}$. For $r\ge14$, induction gives $256(3r+16)+1\le2^r$ (the right-hand side doubles at each step). Therefore $(3r+16)m+16\le4^r\le n$. Combining the inequalities gives $\delta>2^{-n}$. Finally $5^n>9n$ for $n\ge2$, so multiplying the bound for $\delta$ by $n$ gives the claimed separation.
