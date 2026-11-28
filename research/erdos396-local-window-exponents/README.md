# Sharp fixed-prime exceptions for central binomial divisibility

Fix a prime $p$ and a nonempty finite set $S$ of distinct nonnegative integers. Let $E_{p,S}(D)$ count the integers $\max S<n<p^D$ for which
$$
 v_p\binom{2n}{n}<\sum_{i\in S}v_p(n-i).
$$
The Erdős 396 window of length $k+1$ has $S=\{0,\ldots,k\}$.
Write $c_p(u)=v_p\binom{2u}{u}$ and
$$
 b_i=\sum_{j\in S\setminus\{i\}}v_p(|i-j|)-c_p(i).
$$
For an interval the sum of difference valuations is $v_p(i!(k-i)!)$.

Define two polynomials $P,Q$ as follows.
For $p=2$, take $P(z)=z^2$, $Q(z)=1-z-z^2$.
For odd $p$, put $h=(p-1)/2$ and take
$$
 P(z)=hz+(p-1)z^2,\qquad Q(z)=1-hz-pz^2.
$$
Let $r$ be the positive zero of $Q$, and put $\lambda=1/r$ and
$$
 K_p=\frac{P(r)}{-r(1-r)Q'(r)}.
$$

**Theorem.** For fixed $p,S$, as $D\to\infty$,
$$
 E_{p,S}(D)\sim K_p\lambda^D\sum_{i\in S}\lambda^{b_i-1}.
$$
The rate depends only on $p$. At $p=2$ it equals the golden ratio. At odd $p$ it equals $(h+\sqrt{h^2+4p})/2$. For arbitrary real $X$ the corresponding count below $X$ is $\Theta_{p,S}(X^{\log_p\lambda})$, by sandwiching $X$ between successive powers of $p$. This gives a sharp power for each fixed prime. The uniformity in $p$ required by the moving-cutoff step remains open here.

## Counting unit words

Represent an integer by a fixed-length base-$p$ word from low to high, retaining leading zeroes at the high end. Its weight is its length plus the number of outgoing carries when it is doubled, starting with incoming carry zero. This counts a carry from the top digit. A subsequent zero digit clears it. Kummer's theorem therefore identifies the carry count with $c_p$ of the represented integer.

Let $F(z)$ count all finite words by weight, including the empty word. Let $U(z)$ count the nonempty words whose first, least significant digit is nonzero. The remaining nonempty words begin with zero, which has weight one and leaves no carry. Consequently $U(z)=(1-z)F(z)-1$.

At $p=2$, the outgoing carry is the digit, independently of the incoming carry. Thus $F=1/(1-z-z^2)$. At odd $p$, the transition matrix, with rows indexed by the incoming carry $0,1$, is
$$
 M(z)=\begin{pmatrix}(h+1)z&hz^2\\hz&(h+1)z^2\end{pmatrix}.
$$
Each digit contributes one unit of length and each outgoing carry a second unit. Summing $e_0^T M(z)^j\mathbf1$ over $j\ge0$ gives $F(z)=(1+z)/Q(z)$. This is the equal-variable specialization of the standard length-and-carry distribution. In both cases $U=P/Q$.

Write $A(t)$ for the number of unit words of weight at most $t$, taking $A(t)=0$ for $t<0$. Its generating function is $P/((1-z)Q)$. The other zero of $Q$ is negative and has strictly greater modulus than $r$, since the coefficient of $z$ in $Q$ is strictly negative. Also $0<r<1$. The unique dominant pole is simple, so partial fractions give $A(t)\sim K_p\lambda^t$.

## Separating the shifted factors

Fix $H\ge1$ such that $p^H>2\max S$. If $n\bmod p^H=i\in S$, write $n=i+p^a u$, where $a\ge H,\ u\ge1,\ p\nmid u$. This representation is unique since $n>\max S$. For $j\ne i$ one has $v_p(n-j)=v_p(|i-j|)<H$. Because $2i<p^a$, doubling the low $a$ digits of $n$ generates $c_p(i)$ carries and sends no carry into $u$. Consequently failure is equivalent to
$$
 c_p(u)<a+b_i.
$$
When $D\ge H$, $n<p^D$ is equivalent to $u<p^{D-a}$. Represent $u$ with exactly $\ell=D-a$ digits. The count for this $i$ is exactly the number of unit words satisfying both
$$
 \ell+c_p(u)\le D+b_i-1,\qquad \ell\le D-H.
$$
This encoding is a bijection. Choosing a longer high-zero-padded word for the same $u$ changes $a$ and hence $n$.

Removing the length restriction changes this count by $o(\lambda^D)$. Indeed, a discarded word has $D-H<\ell\le D+b_i-1$ and at most $H+|b_i|$ carries. Let $g=1$ for $p=2$ and $g=h+1$ for odd $p$. At each position with no outgoing carry there are at most $g$ digit options, regardless of the incoming carry. Specifying the bounded number of other positions, with at most $p$ digits each, bounds the number of such words by $O_{p,S}(D^{O_{p,S}(1)}g^D)$. Here $g<\lambda$. For odd $p$, evaluating $x^2-hx-p$ at $x=h+1$ gives $-h<0$. For $p=2$, $g=1$.

If the low $H$ digits do not equal any $i\in S$, each factor valuation is less than $H$, so failure again implies a bounded total carry count. The same word estimate applies to all such $D$-digit endpoints. Summing the individual counts $A(D+b_i-1)+o(\lambda^D)$ proves the theorem.

For the single factor $S=\{0\}$, the word bijection works with $H=0$. Its weight bound already forces $\ell\le D-1$. Thus $E_{p,\{0\}}(D)=A(D-1)$ exactly. For example the binary counts have generating function $z^3/((1-z)(1-z-z^2))$, and equal $F_D-1$ for $D\ge1$, where $F_1=F_2=1$.

## Sources

Kummer’s carry theorem and Pomerance's exceptional-set bound give the underlying local divisibility framework. Ford and Konyagin study density when one asks for all prime factors of powers of $n$ simultaneously. Sakib gives the bivariate carry generating function for odd-prime doubling. The shift-dependent asymptotic uses that carry enumeration together with the decomposition by the unique highly divisible factor. [Pomerance](https://math.dartmouth.edu/~carlp/amm2015.pdf) · [Ford–Konyagin](https://ford126.web.illinois.edu/wwwpapers/binomial.pdf) · [Sakib, Theorem 1](https://doi.org/10.33774/coe-2026-1w9zm) · [Erdős 396](https://www.erdosproblems.com/396)
