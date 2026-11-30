# Triple intersections of diameter circles in odd regular polygons

Scott R. Shannon asked whether three distinct diameter circles of an odd regular polygon can meet away from its vertices. Each circle is determined by a chord of the polygon. Zach Shannon contributed code for the source enumeration. The related classical problem of Poonen and Rubinstein concerns straight diagonals. [Original question and diagrams](https://oeis.org/A358746) · [Straight diagonal intersections](https://arxiv.org/abs/math/9508209)

We prove that **a nonvertex triple intersection would have to use five or six distinct endpoints**. We give an exact polynomial test for each remaining case. They verify the conjecture for every odd polygon from 3 through 101. A uniform finite reduction below shows that an odd-order counterexample, if one exists, has bounded order. The bound is much larger than the range checked.

## Shared endpoints

Write the vertices as complex numbers of absolute value one. The circle with diameter endpoints $a,b$ has equation
$$
(p-a)(\bar p-\bar b)+(p-b)(\bar p-\bar a)=0.
$$
Suppose $p\ne a$ belongs to the circles $ab$ and $ac$. Then $pb$ and $pc$ both lie on the line perpendicular to $pa$ through $p$, unless one of $b,c$ equals $p$. In both cases $p$ is the orthogonal projection of $a$ onto the line $bc$. Reflection in this line takes $a$ to $b+c-bc\bar a$, so $2p=a+b+c-bc\bar a$. The Lean proof derives this identity by subtracting the two displayed equations.

A third circle through $a$ would force its other endpoint onto the same line as $b,c$. Three distinct points of the unit circle cannot be collinear. For a path of three edges $ab,ac,be$, a nonvertex common point forces $bc$ and $ae$ to be perpendicular. For unit points the ratio $(c-b)/(\bar c-\bar b)$ equals $-bc$. Perpendicular lines have opposite direction ratios, so $bc=-ae$. Raising both sides to the odd polygon order gives $1=-1$. This argument includes the triangle case $e=c$. The three-edge graphs on at most four endpoints consist of a star, a path, or a triangle.

If the third chord $ef$ is separate, let $U=a+b+c-bc/a$ and let $V$ be the expression obtained by replacing every endpoint by its reciprocal. The projection lies on $ef$ exactly when
$$
F_5=UV-(e^{-1}+f^{-1})U-(e+f)V+2(e/f+f/e)=0.
$$
The projection is off the polygon vertices. It cannot equal $a$, since $a,b,c$ are not collinear. Any other polygon vertex on the circle $ab$ must equal $b$, by the inscribed-angle theorem and absence of antipodal vertices. Projection to $b$ would force $ac$ to be a diameter of the unit circle, also impossible. Thus a zero of $F_5$ at five distinct odd-order roots gives a counterexample.

## Six distinct endpoints

For a chord with endpoints $a,b$ form the row $(u,v,g)=(a^{-1}+b^{-1},a+b,a/b+b/a)$. The circle equation for $p$ and $q=\bar p$ is $2pq-up-vq+g=0$. For three rows, subtract the first row from the second and third, obtaining $(s,t,h)$ and $(l,m,k)$. Write
$$
D=sm-lt,\quad U=hm-kt,\quad V=sk-lh,\quad
F_6=2UV-uUD-vVD+gD^2.
$$
Every common point has $U=Dp$, $V=Dq$, and hence $F_6=0$.

Conversely, for unit endpoints $D=-\bar D$ and $V=-\bar U$. If $D\ne0$, a zero of $F_6$ gives the common point $U/D$. The subtracted equations hold by Cramer's rule. The point cannot be a polygon vertex because on an odd polygon a vertex on a diameter circle must be one of that chord's ends.

If $D=0$, the three values of $v$ are collinear. They are distinct: half of $v$ is the chord midpoint, and a nonzero midpoint uniquely determines a chord of the unit circle. Odd order excludes zero midpoints. Since $g=|v|^2-2$, the three heights $g$ cannot be affine in the position along the common line. The restriction of squared distance to a nonconstant affine line has strictly positive quadratic coefficient. Hence $U\ne0$: writing the collinear differences as $t,m$ with $m/t$ real, $U=0$ would say $k=(m/t)h$. Now $F_6=-2|U|^2\ne0$. This also explains why clearing the determinant creates no spurious triple in the six-endpoint test.

In the [Lean reduction](DiameterCircles.lean) the variables are powers of one primitive root, and a rational polynomial vanishes there exactly when the cyclotomic polynomial divides it. Both open hypotheses use only natural indices and rational polynomials. The proof of sufficiency and the exclusion of every three- or four-endpoint configuration are kernel checked.

## Exact finite checks

The [verifier](verify.cpp) tests odd polygon sizes using primitive roots in prime fields whose characteristic is $1$ modulo the polygon size. It verifies primality and the exact order of the chosen root. For non-common-endpoint triples it tests the six-slot residual, allowing shared endpoints in its rows. An integer polynomial that vanished at a complex primitive root would be divisible over the integers by the monic cyclotomic polynomial and hence vanish at every primitive root of the same order in these fields. Nonvanishing at one specialization therefore excludes a complex concurrence. In a triple with a common endpoint the program instead certifies $D\ne0$ there; the known common endpoint is then the unique solution of the subtracted equations.

The program rotates a shortest chord so that its short arc starts at index zero. Ties can produce repeated tests. The [output](verification.txt) records the order, both primes, number of candidate triples and number requiring the second prime. Through order 101 it checked 1,951,387,075 candidates and needed the second prime 188 times, with no unresolved triple. A separate internal reviewer rotated a longest chord, chose different primes and used $g=uv-2$. An unreduced run also enumerated all 220,912,639 unordered triples cumulatively through odd order 39. These computations do not decide larger orders.

## A finite bound on counterexample order

Let $T=7168$, $B=12^5$, let $M$ be the product of the odd primes at most $T$, and let $P$ be any fixed prime exceeding $B$. If a counterexample exists, one occurs at an odd order **at most $MPB$**. Equivalently, it suffices to check the one polygon whose order is the odd part of $MP\operatorname{lcm}(1,\ldots,B)$. Both are theoretical cutoffs.

To prove this, take one of the two Laurent polynomials $F_5,F_6$ and a bad tuple of distinct odd-order roots. Rotate the first endpoint to $1$, leaving $d\le5$ independent variables. Rotation preserves circle incidence. Before collecting terms $F_5$ has at most 36 terms. For $F_6$, each minor has at most 32 terms, since it is the difference of two products of sums of at most four monomials. Each row entry has at most two terms, giving at most $(1+2+2+2)32^2=7168$ terms in $F_6$ when coefficients are retained. Every exponent vector has $\ell^1$ norm at most six, by counting the endpoint or inverse-endpoint factors in its term. Setting one endpoint to $1$ only decreases this norm.

Partition the evaluated relation, with its nonzero rational coefficients, into minimal vanishing subsums. In each block take exponent differences relative to one fixed term. Mann's theorem implies that each corresponding ratio is a root of unity of squarefree order with all prime factors at most the block length. The ratios have odd order and therefore belong to $\mu_M$. Let $L\subseteq\mathbb Z^d$ be the lattice generated by these exponent differences. The original tuple defines a character $\chi:\mathbb Z^d\to\mu_{\mathrm{odd}}$ whose restriction to $L$ lies in $\mu_M$. Any new character agreeing on $L$ preserves every vanishing block, since it multiplies all the terms of each block by the same factor. This is the classical input from [H. B. Mann, 1965](https://doi.org/10.1112/S0025579300005210). Effective descriptions of general torsion cosets are due to [Aliev and Smyth](https://arxiv.org/abs/0704.1747).

Let $L^{\mathrm{sat}}$ be the saturation of $L$, of rank $r$. Let $s$ be the largest Smith invariant of $L$ in its saturation, taking $s=1$ for $r=0$. The product of the invariant factors divides each nonzero maximal minor of a row matrix generating $L$. Every row has Euclidean norm at most 12, so Hadamard's bound gives $s\le12^r\le B$. Since $sL^{\mathrm{sat}}\subset L$, the values of $\chi$ on the saturation have order dividing $Ms$. Extend this restriction to a character $\chi_0$ by choosing a direct complement of the saturated subgroup and assigning it value $1$.

It remains to preserve distinctness. For each pair of distinct endpoints let $v$ be its exponent difference, including differences from the endpoint fixed at $1$. There are at most 15. If $v\in L^{\mathrm{sat}}$, then $\chi_0(v)=\chi(v)\ne1$. Otherwise a matrix of $r$ independent generating rows augmented by $v$ has a nonzero $(r+1)$-minor, still of absolute value at most $12^{r+1}\le B$ since $r+1\le d$. Reduction modulo $P$ preserves that independence and the rank of $L$. Each such $v$ cuts out a proper hyperplane in the annihilator of $L$ in $(\mathbb F_P)^d$. Fewer than $P$ proper hyperplanes cannot cover this space. Choose a vector in the annihilator outside them and use its dot products to define a $\mu_P$-valued character $\psi$. For $v$ in the saturation, $s v\in L$ and $P\nmid s$, so $\psi(v)=1$. For all other required differences $\psi(v)\ne1$. As $P\nmid Ms$, the product $\chi_0\psi$ distinguishes every pair. Its image has odd order dividing $MsP$. The preserved vanishing relation, with distinct endpoints, gives a genuine common point by the two geometric converses above. Finally $s\le B$ implies $s\mid\operatorname{lcm}(1,\ldots,B)$, and regular polygons embed in polygons of any multiple of their order.
