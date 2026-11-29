# Sparsity at each fixed odd prime in Adamchuk’s conjecture

Let $R(n)$ be the reduced-numerator ratio of A130654. For every fixed odd prime $p$,
$$
 \#\{1\le n\le X:p\mid R(n)\}=O_p(1+\log^*X),
$$
where $\log^*$ counts iterations of the natural logarithm needed to reach a value at most one. Consequently, for every nonempty finite set $S$ of primes, all but $O_S(1+\log^*X)$ of the $S$-smooth indices $n\le X$ satisfy Adamchuk’s conjecture. In particular their relative density is one, even when $S$ includes primes outside the computed range. [Conjecture and original sequence](https://oeis.org/A130654)

Write $v_p$ for the normalized valuation. If $p\mid R(n)$, then $p\mid n$ and the tangent coefficient has positive valuation. Its formula gives
$$
 v_p(B_{2n}/(2n))\ge 1+v_p((2n)!)-v_p(2n)-v_p(4^n-1)
 \ge (2/p)n-O_p(\log(2n)).
$$
Indeed the factorial contains at least $\lfloor2n/p\rfloor$ factors of $p$. If $d$ is the multiplicative order of 4 modulo $p$, the last valuation is zero for $d\nmid n$, and otherwise equals $v_p(4^d-1)+v_p(n)$ by lifting the exponent. The case $p=3$ is empty by von Staudt–Clausen. At $p\ge5$, the residue class $2n\equiv0\pmod{p-1}$ is likewise excluded. Thus it suffices to treat one fixed even residue $2\le l\le p-3$.

Put $s=(2n-l)/(p-1)$. The Kubota–Leopoldt branch $F_l(s)$ at nonnegative integral $s$ equals $-(1-p^{2n-1})B_{2n}/(2n)$. It is a nonzero restricted power series in $s$ on $\mathbb Z_p$, including on singular irregular branches. Indeed Kellner’s general Mahler expansion has terms $p^j z_j\binom{s}{j}$ with $z_j\in\mathbb Z_p$. In the monomial basis every coefficient of the $j$th summand has valuation at least $j-v_p(j!)$, tending to infinity, so the sum converges in the restricted power-series algebra. At zero its value is a nonzero multiple of the nonzero rational $B_l/l$. [Kellner, Definition 4.2 and Proposition 4.26 of the preprint](https://arxiv.org/pdf/math/0409223)

By Strassmann's theorem, $F_l$ has only finitely many zeros $z$ in $\mathbb Z_p$. Each has a finite multiplicity $d_z$, and near $z$ one has $v_p(F_l(s))=d_z v_p(s-z)+O_{p,l}(1)$ by the power-series expansion about $z$. Off disjoint neighborhoods of these zeros the valuation is bounded by compactness. Therefore, after finitely many initial indices, a bad $n$ in this branch belongs to the class of some zero $z$ and satisfies $v_p(s-z)\ge c_z n$ with a fixed $c_z>0$. This argument does not assume simplicity of the zeros.

If $n<n'$ correspond to the same zero, then $v_p(s'-s)\ge c_z n$ by the ultrametric inequality. Since $s'-s=2(n'-n)/(p-1)$, the positive integer $n'-n$ is at least $p^{c_z n}$. Thus the indices in each of finitely many classes grow at least exponentially at every step. For an explicit count, put $a=c_z\log p$ and $y=an/2$. For sufficiently large indices the next scaled value is at least $(a/2)e^{2y}\ge e^y$. Iterating the logarithm proves the bound for that class and summing proves the first assertion. For $S$-smooth indices all prime divisors of $R(n)=\gcd(\operatorname{num}([x^{2n-1}]\tan x),2n)$ belong to $S\cup\{2\}$, so summing over the odd primes in $S$ proves the second. The total number of $S$-smooth indices is at least of order $\log X$, by taking powers of one member of $S$.
