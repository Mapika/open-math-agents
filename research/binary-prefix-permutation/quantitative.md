# Effective bounds for Sigrist's binary-prefix permutation

Rémy Sigrist's [A316993](https://oeis.org/A316993) starts at 2. Each next term is the least unused positive integer whose binary expansion prefixes the new partial sum. The finite comparison in the accompanying permutation proof gives polynomial bounds for both individual jumps and the time needed to collect an initial interval.

**Theorem.** Write $S$ for the partial sum immediately before any term $x$ after the seed, $j$ for the number of suffix digits appended to the binary expansion of $x$ to produce that of $S+x$, and $A_j=2^j-1$. With $K=1024$,
$$
S\le K A_j^3,\qquad x^3\le K S^2.
$$
For every positive integer $H$, all of $1,\ldots,H$ occur by a partial sum at most $48KH^3$, hence within the first $314H^{3/2}$ terms. The constants are explicit and not optimized.

**Predecessors.** The second term is 1. Subsequently the previous sum exceeds every previously used value and itself qualifies, so there is always a next term. Distinctness and unbounded partial sums follow. The depth $j$ is positive and unique, because the binary representation of $S+x>x$ strictly extends that of $x$. The literal source inequalities are
$$
 A_jx\le S\le A_j(x+1).
$$
The upper endpoint is included: the largest $j$-digit suffix is $2^j-1$.

Given an event $(P,z)$ of depth $k$ and $r>k$, put $v=\lfloor P/A_r\rfloor$. If $v\ge A_r\ge3$, the integer $v$ qualifies at $P$. Indeed $P+v=2^r v+(P\bmod A_r)$. It is smaller than $z$, because $A_r>2A_k$ and $A_k(z+1)\ge P\ge A_r v$. It was therefore chosen earlier by greediness, and it is too large to be the seed. If that earlier event has depth $l$ and preceding sum $P'$, then $P'\ge A_l v$ and $P'+v\le P$. If $l\ge r$ these give $(A_r+1)v\le P<A_r(v+1)$, contradicting $v\ge A_r$. Thus $l<r$.

**Depth bound.** Induct strongly on $j\ge1$. Suppose an event at depth $j$ has
$S>K a^3$, where $a=A_j$, $b=2a+1=A_{j+1}$ and $c=2b+1=A_{j+2}$. The two predecessor values $p=\lfloor S/b\rfloor$ and $y=\lfloor S/c\rfloor$ meet the preceding test: $S>c^2$ because $c\le7a$. The predecessor for $p$ has depth $j$ as shown just below; write $U$ for its preceding sum. Then $U\ge ap\ge (a/b)S-a\ge S/3-a>b^2$. Hence at $U$ there is also a predecessor with value $q=\lfloor U/b\rfloor$ and depth below $j+1$.

Here is the common estimate excluding predecessor depths $l<j$ at each stage. Both first values $p,y$ exceed $aS/b^2-2$, since $b^2>ac$. When $U$ has depth $j$, the estimate on $U$ gives the same lower bound for $q$. Now
$$
\frac{a^2}{b}-\frac{a-1}{2}=\frac{a+1}{2b}>\frac14 .
$$
Squaring gives $a^4/b^2>(a-1)^2/4+1/16$. Thus every predecessor value in question exceeds $K((a-1)/2)^2$, since $K/16>2$. If $1\le l<j$, then $A_l\le(a-1)/2$ and its preceding sum exceeds $K A_l^3$, contrary to induction. At $j=1$ there is no smaller positive depth. Applying this estimate first to $p,y$, then to $q$, shows that $p,q$ have depth $j$ and $y$ has depth $j$ or $j+1$.

Let $W,V$ be the preceding sums at $q,y$ respectively and let $d$ be $a$ or $b$ according to the depth at $y$. The source inequalities together with the three floors give
$$
 |U-aS/b|\le a,\quad |V-dS/c|\le d,\quad
 |q-aS/b^2|\le2,\quad |W-a^2 S/b^2|\le3a .
$$
For example, $W=aq+e$ with $0\le e\le a$, and $|U/b-aS/b^2|\le a/b$. The endpoint $U+p$ differs from $(a+1)S/b$ by at most $a+1$; $W+q$ differs from $a(a+1)S/b^2$ by at most $3a+2$.

If $d=b$, the ideal location $bS/c$ is strictly between $aS/b$ and $(a+1)S/b$. The gaps divided by $S$ are $(a+1)/(bc)$ and $(3a+2)/(bc)$. If $d=a$, multiply those same three ideal endpoints by $a/b$, obtaining $a^2S/b^2<aS/c<a(a+1)S/b^2$. All four gaps exceed or equal $S/(63a)$ because $b\le3a$, $c\le7a$, and $a/b\ge1/3$. In each comparison the combined error of the two endpoints is at most $8a$, whereas $S/(63a)>8a$. Thus $U<V<U+p$ in the first case and $W<V<W+q$ in the second. No event starts strictly between another event's preceding sum and its sum after the step. This contradiction proves the first bound. Since $ax\le S$, it also gives $x^3\le KS^2$.

**Collecting all small integers.** Take $A=2^r-1$ least among Mersenne numbers at least $8KH^2$, so $A\le16KH^2$. For each $h=1,\ldots,H$ take the first partial sum $S_h\ge Ah$. Its preceding sum $P$ satisfies $P<Ah$, and the jump bound gives $S_h-P\le (K P^2)^{1/3}\le A/2$. These crossings occur after the seed, since $A>2$. Hence $Ah\le S_h<A(h+1)$, and $h$ qualifies at $S_h$. The crossings are strictly ordered; induction on $h$ shows that $h$ has occurred by the next term after $S_h$, since all smaller positive integers are already used. Also $K(H+1)^2\le A$, so the jump immediately after $S_H$ is at most $A$. The partial sum after it is at most $A(H+2)\le48KH^3$. Finally $N$ distinct positive terms have sum at least $N(N+1)/2$, so $N\le\sqrt{96K}\,H^{3/2}<314H^{3/2}$ suffices at that crossing.
