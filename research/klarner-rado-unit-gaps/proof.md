# Unit gaps in the Klarner–Rado orbit exceed Cloitre’s proposed rank slope

Let $S$ be the closure of $1$ under $f(t)=2t+1$ and $g(t)=3t+1$, and let $a(j)$ be the one-based index in its increasing enumeration of the upper endpoint of its $j$th unit gap. We prove
$$
 a(j)>4.005\,j\qquad\text{for infinitely many }j.
$$
Consequently the registered conjecture that $a(j)/j$ converges to a number in $[3.8,3.9)$ is false. Whether this quotient has a limit remains open here. Cloitre’s 2002 entry described its proposed constant as “around 3.8”; no precise error margin was given there. [Cloitre’s entry](https://oeis.org/A073942) · [Klarner–Rado orbit](https://oeis.org/A002977) · [registered interval](https://github.com/lefttosolve2/open-math-agents/pull/61591)

Write $K(X)=\#(S\cap[1,X])$ and let $U(X)$ count the integers $v\le X$ for which both $v$ and $v-1$ are in $S$. Every $m\in S$ gives such a pair $6m+3=f(g(m)),6m+4=g(f(m))$, so there are infinitely many unit gaps. If eventually $a(j)\le d j$, then for large $X$
$$
 K(X)<a(U(X)+1)\le d(U(X)+1).
$$

## A restriction on the other unit gaps

Every orbit element is 0 or 1 modulo three, by induction on its construction. Every even orbit element is an image under $g$, so equals 4 modulo six. Every unit gap therefore runs from $6m+3$ to $6m+4$ with $m\ge0$. The first endpoint must be an image under $f$ and the second under $g$. Thus $3m+1$ and $2m+1$ both belong to $S$. The case $m=0$ contributes a single gap.

If $m>0$ and $m\notin S$, the two intermediate terms must instead have arisen under $f$ and $g$, respectively. Consequently $2\mid m$, $3\mid m$, and on putting $m=6r$ we have $9r,4r\in S$. The first is odd since an even orbit element cannot be divisible by three. The second is an even orbit element, so $r\equiv1\pmod3$. Write $r=6h+1$. Since $4r$ must arise under $g$, the integer $t=(4r-1)/3=8h+1$ belongs to $S$. The upper endpoint $6m+4$ equals $27t+13$. In particular, with $K_1(X)=\#\{t\in S:t\le X,\ t\equiv1\pmod 8\}$,
$$
 U(X)\le 1+K(X/6)+K_1(X/27).\tag{1}
$$

For each word $w$ of length ten on $f,g$ write $w(t)=A_w t+B_w$. Let $W$ contain the words for which $A_wt+B_w\equiv1\pmod8$ is solvable in integers, equivalently $\gcd(A_w,8)\mid 1-B_w$. Every member of $S$ either has a representation of length less than ten or comes by applying some suffix of length ten to another orbit member. There are at most $2^{10}-1$ values with a shorter representation. Since $B_w\ge0$, we obtain
$$
 K_1(X)\le 1023+\sum_{w\in W}K(X/A_w).\tag{2}
$$
Representations in this upper bound may overlap.

## An exponent forced by distinct orbits

Put $s=63/80$. We claim $K(X)$ is not $O(X^s)$. The affine maps associated to distinct words of the same length are distinct. Indeed, conjugating their inverses by negation gives the maps $t\mapsto(t+1)/2$ and $t\mapsto(t+1)/3$ in reversed word order. They take the interval $[1/2,1]$ into the disjoint subintervals $[3/4,1]$ and $[1/2,2/3]$. Cancelling any common outer letters establishes the claim by induction.

A length-$l$ word with $j$ occurrences of $f$ has slope $A=2^j3^{l-j}$. For fixed $j$, different words have different intercepts and hence distinct values at 1 in $S$. These values are at most $2A$, because $B+1\le A$ initially and this inequality persists after either outer letter. If $K(X)\ll X^s$, we would have $\binom{l}{j}\ll (2A)^s$ uniformly. Multiplying by $A^{-s}$ and summing over $j$ gives
$$
 (2^{-s}+3^{-s})^l\ll l+1,
$$
which is impossible since $2^{-s}+3^{-s}>1$. This argument counts distinct values at each fixed slope and allows coincident values at different slopes. Erdős and Lagarias gave bounds for affine orbit growth. Shamazov and Talambutsa also used equal-slope words to bound sizes of distinct orbits. Here this method supplies the lower growth obstruction specifically for the two maps. [Lagarias](https://doi.org/10.4169/amer.math.monthly.123.08.753) · [Shamazov and Talambutsa](https://arxiv.org/abs/2507.06875)

## The finite inequality

Define $Z=6^{-s}+27^{-s}\sum_{w\in W}A_w^{-s}$. The numbers of words of $W$ in order of $j=0,\ldots,10$ are
$$
 (1,5,10,14,23,24,16,6,1,0,0).
$$
They follow from starting at $(A,B)=(1,0)$, replacing $(A,B)$ by $(mA,mB+1)$ for $m=2,3$ ten times, then testing the gcd criterion above. Exact integer powers give
$$
 0.579347<2^{-s}<0.579348,\qquad
 0.420985<3^{-s}<0.420986.
$$
The two lower bounds sum to more than one. Substituting the upper bounds into $Z$ gives $4.005Z<1$ by rational arithmetic. The companion Python certificate verifies every integer and rational comparison without floating point. The printed decimal values are for reference.

If $a(j)\le4.005j$ eventually, (1) and (2) would imply at every sufficiently large integer $X$
$$
 K(X)\le C_0+4.005\left(K(X/6)+\sum_{w\in W}K(X/(27A_w))\right).
$$
All arguments on the right are strictly smaller than $X$. Strong induction gives $K(X)\le C X^s$: the induction step is at most $C_0+4.005CZ X^s$, and $C$ can cover both $C_0/(1-4.005Z)$ and the finitely many initial ratios. We take $K$ at the floor of a real argument, with $K(0)=0$. This contradicts the growth obstruction and proves the assertion.

As a numerical check, direct forward marking through $10^9$ gives 9,830,841 orbit values, 2,400,015 unit gaps, and 2,398,434 gaps of the basic form $6m+3,6m+4$ with $m\in S$. The proof uses only the finite ten-letter certificate.
