# The parity of inversions of sixteenth powers modulo a prime

For an odd prime $p$, let $N_e(p)$ count the strict inversions in the list of least nonnegative residues $1^e,2^e,\ldots,((p-1)/2)^e$ modulo $p$. We prove all three parts of Zhi-Wei Sun’s [2019 conjecture A309012](https://oeis.org/A309012):
* if $p\equiv1\pmod{16}$, then $N_{16}(p)$ is even;
* if $p\equiv9\pmod{16}$, then its parity equals that of the number of quadratic residues $0<k<p/4$;
* if $p\equiv3,5\pmod8$, then $N_{16}(p)\equiv\lfloor(p-3)/8\rfloor\pmod2$.

For $p\equiv1\pmod4$ our proof gives a common formula for **every positive exponent $e=4b$ with $b$ even**. Put $m=(p-1)/4$, $d=\gcd(m,b)$ and $r=(m-d)/2$. In $\mathbb F_p$ the formula is
$$
 (-1)^{N_{4b}(p)}=\left(\frac{(-1)^{r+1}}{4d}\right)^m.\tag{1}
$$
Signs in this field distinguish the two parities. Inverses of $4d$ exist since $d\mid m$.

Sun proved a sign formula for ordering squares when $p\equiv3\pmod4$, from which the $3\pmod8$ case also follows by taking the eighth-power permutation on the quadratic residues. Huang proved the balanced pairing theorem for the pairs obtained by multiplication by a square root of $-1$. His crossing criterion underlies the pairing used below. When $p=8k+5$, the sixteenth-power fibers are exactly Huang’s pairs, and his crossing count $\binom{2k+1}{2}/3$ has parity $k$, giving this branch as another earlier consequence. The additional calculation here resolves the crossings separately by the quotient of two fourth powers, then omits precisely the pairs whose sixteenth powers coincide. [Sun](https://arxiv.org/abs/1809.07766) · [Huang, Theorems 1.3 and 2.1](https://arxiv.org/abs/2008.10152) · [related power-permutation results of Wang and Wu](https://arxiv.org/abs/1810.03006).

## An elementary descent identity

Write $H=\mathbb F_p^\times/\{\pm1\}$, represented in the natural order by $1,\ldots,(p-1)/2$. Let $[y]$ be the representative of $y$ in this interval. For $c\ne0,\pm1$ in the field put $D(c)=\#\{x\in H:[cx]<x\}$. Writing $\chi$ for the quadratic character, we have
$$
 (-1)^{D(c)}=\chi(c^2-1).\tag{2}
$$
Choose a positive even lift $c>1$. The difference of floors $\lfloor(c+1)x/p\rfloor-\lfloor(c-1)x/p\rfloor$ equals 1 exactly when $[cx]<x$, since it counts multiples of $p$ within distance $x$ of $cx$. The endpoints are nonmultiples and $2x<p$.

For positive odd $a$ prime to $p$, the parity of $\sum_{x\in H}\lfloor ax/p\rfloor$ gives the sign $\chi(a)$ by Eisenstein’s form of Gauss’s lemma. Indeed, write $ax=pq_x+r_x$ with $0<r_x<p$, and put $\epsilon_x=1$ for $r_x>p/2$, zero otherwise. Then $q_x\equiv x-[ax]-\epsilon_x\pmod2$. Multiplication by $a$ permutes the folded representatives $[ax]$, so the two sums of $x$ and $[ax]$ cancel. Multiplying $ax\equiv(-1)^{\epsilon_x}[ax]\pmod p$ over $H$ gives $(-1)^{\sum\epsilon_x}=a^{(p-1)/2}=\chi(a)$. Applying this to $c+1,c-1$ proves (2).

## Counting crossings by the ratio of the two pairs

Suppose $p\equiv1\pmod4$, and choose $t$ with $t^2=-1$. Multiplication by $t$ partitions $H$ into unordered pairs $P=\{x,[tx]\}$. The value of $x^{4b}$ is constant on each pair. For two pairs with different values, their four comparisons contribute an odd number of inversions exactly when their endpoints interleave. In fact the counts in interleaving order are 1 or 3, in separated order 0 or 4, and in nested order 2. Two pairs with equal values give zero.

The pair labels $x^4$ biject the pairs with the subgroup $Q=(\mathbb F_p^\times)^4$ of size $m$. Two labels give equal $4b$th powers exactly when their quotient lies in $J=\{h\in Q:h^b=1\}$, of size $d$. All labels outside $J$ occur in distinct inverse pairs $h,h^{-1}$, since $b$ is even. Choose one $h$ from each such inverse pair and choose $u$ with $u^4=h$. As $P$ runs over the pairs, $(P,uP)$ counts each unordered pair of labels of ratio $h$ or $h^{-1}$ exactly once.

For this fixed ratio the number of crossings has sign $(-1)^{D(u)+D(t/u)}$. To see this, give the four distinct endpoints the cyclic order
$$
 x,\quad [ux],\quad [tx],\quad [tux],\quad x.
$$
The chords connecting opposite endpoints interleave exactly when the number of descents around this cycle is odd: starting at the smallest endpoint, the interleaving orders are the increasing and the decreasing circular orders, with one and three descents. The other four orders have two. The first and third directed edges, over all $P$, are precisely the edges $y\mapsto[uy]$ for every $y\in H$. The second and fourth similarly give $y\mapsto[(t/u)y]$ because $t^2=-1$ acts trivially on $H$. Formula (2) therefore gives the sign at this ratio as
$$
 \chi\big((u^2-1)((t/u)^2-1)\big)=\chi(1-u^4)=\chi(1-h).
$$

Let $T$ be the selected inverse representatives outside $J$, so $|T|=r$, and put $P_0=\prod_{h\in T}(1-h)$. We have proved $(-1)^{N_{4b}(p)}=\chi(P_0)$. On the one hand
$$
 \prod_{h\in Q\setminus J}(1-h)=m/d
$$
by evaluating $(X^m-1)/(X^d-1)=1+X^d+\cdots+X^{m-d}$ at $X=1$. On the other hand $(1-h)(1-h^{-1})=-(1-h)^2/h$. Consequently
$$
 P_0^2=(-1)^r(m/d)\prod_{h\in T}h.
$$
Raise this identity to the $m$th power. Each $h^m=1$, $P_0^{2m}=\chi(P_0)$, and $m=-1/4$ in $\mathbb F_p$. This proves (1), including the empty-product case.

For $b=4$ and $p\equiv1\pmod{16}$ we have $d=4$ and $4\mid m$, so (1) gives $16^{-m}=1$. For $p\equiv9\pmod{16}$ we have $d=2$ and $m$ even, giving $8^{-m}=2^m$, since $2^{4m}=1$. Here 2 is a square. Multiplication by 2 therefore permutes, up to signs, the $m$ quadratic residues in $(0,p/2)$. If $R$ of these are below $p/4$, then $m-R$ acquire a minus sign. Multiplying their representatives gives $2^m=(-1)^{m-R}=(-1)^R$. For $p=8k+5$ we have $m=2k+1$, $d=1$, $r=k$, and $4^m=\chi(2)=-1$. Formula (1) reduces to $(-1)^k$, as required.

## Primes congruent to three modulo eight

Write $p=8k+3$ and $n=(p-1)/2=4k+1$. The group $H$ has odd order, so squaring is a permutation. Its fourth iterate, $x\mapsto[x^{16}]$, is an even permutation. Because $-1$ is a nonsquare, exactly one of $j,p-j$ is a quadratic residue for $1\le j\le n$. Lifting the increasing list of folded representatives to quadratic residues gives $j$ for residues and $p-j$ for nonresidues. For $j<l$, the lift at $j$ exceeds that at $l$ exactly when $j$ is a nonresidue. The original list of sixteenth powers is this lifted list precomposed with an even permutation, so its inversion parity is that of $\sum_{\chi(j)=-1}(n-j)$, equivalently the number of even nonresidues through $n$.

Since $\chi(2)=-1$, the latter equals the number of quadratic residues through $2k$. Exactly $k$ of these $2k$ integers are residues. Indeed put $B=\sum_{j=1}^{2k}\chi(j)$ and $A=\sum_{j=1}^{n}\chi(j)$. The even terms in $A$ contribute $-B$. For the odd terms the bijection $j\mapsto(p-j)/2$ maps to $2k+1,\ldots,n$ and preserves the character since $\chi(-2)=1$. These terms contribute $A-B$, proving $B=0$. This also covers $k=0$.

A forward inversion census using a parity Fenwick tree checked the three claimed branches for all 4,857 applicable odd primes through 65,000. The arguments above establish the conclusions for every prime in their stated ranges.
