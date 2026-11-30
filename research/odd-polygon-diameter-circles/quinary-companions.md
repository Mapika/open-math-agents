# Every odd two-prime order with five as one factor

Let $p$ be an odd prime and let $n=5^a p^b\ge3$ with $a,b\ge0$. Three chords with six distinct endpoints in a regular $n$-gon have no common point on their diameter circles. Together with the [geometric reduction](circles.md) and the [five-endpoint theorem](all-five.md), this proves [Scott R. Shannon's off-vertex simplicity conjecture](https://oeis.org/A359009) throughout this family.

We use the signed Laurent residual $F=\sum_m c_m X^m$ for the six ordered endpoints grouped in three unordered chord pairs. Off-vertex concurrence implies $F=0$. [Prime powers](small-prime-powers.md), [the companion three](three-five-orders.md), [the companion seven](five-seven.md), and [every prime $p\ge347$](mixed-odd.md) follow from earlier results. These leave $11\le p\le337$. The [uniform quinary cutoff](quinary-cutoff.md) states that any remaining counterexample to the six-endpoint residual test gives one at effective quinary order $q=5$ or 25, or at pure $p$-power order. It permits the auxiliary exponent to change. Thus it suffices to exclude 16 and 598 explicitly determined projected label vectors at these two values of $q$.

## The equations

Rotate the first endpoint to 1 and write the remaining five as $\zeta_q^{y_i}t_i$, where each $t_i$ has $p$-power order. For the fixed vector $y$, distribute the 657 terms of $F$ among $q$ lanes $B_j(t)$ according to $m\cdot y\equiv j\pmod q$. Here and below the first coordinate is omitted from exponent rows after this normalization. The relative minimal polynomial of $\zeta_q$ gives
$$
 B_i(t)=B_j(t)\quad\text{whenever }i\equiv j\pmod{q/5}.
$$
The sum of coefficients of each such difference is zero on the retained rows. Let $E$ consist of the endpoint difference rows for pairs with equal quinary labels. Distinctness is exactly $t^e\ne1$ for every $e\in E$.

We also use a moment test. If $t_i=\omega^{d_i}$ for a primitive root of order $p^s>1$ and $f(t)=\sum c_v t^v=0$, then
$$
 \sum_v c_v(v\cdot d)^k\equiv0\pmod p\qquad(0\le k<p-1).
$$
Indeed, in each residue class modulo $p^{s-1}$ the $p$ integer totals at the possible full exponents are equal by $\Phi_{p^s}$. For $s>1$ each total at a first digit is a multiple of $p$; for $s=1$ the full digit totals are equal and the sum of the $k$th powers of all residues is zero modulo $p$ for $0\le k<p-1$ (for $k=0$ take the constant function one). We use only degrees at most four.

## Finding actual equal phases

A rational subspace $U$ of exponent rows imposes $t^u=1$ for all integral $u\in U$ on the branch labeled by its saturation. Initially $U=0$. Combine the coefficients of each lane difference according to equality modulo $U$. Terms in the same class have the same phase on this branch. If $E$ meets $U$, the branch violates an endpoint comparison.

Suppose a combined equation has a positive coefficient $c$ and total positive mass $P$. If $pc>P$, the distinguished positive class must share its actual phase with a class of negative coefficient. Otherwise its full phase bin has signed sum at least $c$. The $p$ full bins in its $p$-adic packet have the same sum, requiring positive mass at least $pc$. The order-one character obeys the same conclusion directly because the total of the equation is zero. A second criterion from [the cutoff calculation](quinary-cutoff.md) applies when there are fewer than $p$ negative classes: no packet has negative common sum, and the total zero forces all packet sums to vanish. Again each positive class meets a negative class. The verifier applies these criteria with lower bound 11, allowing either sign of a lane difference.

Choose one such positive class and branch over all its negative partners. Each branch imposes $t^w=1$ for the difference of physical representative exponents. Since the classes differed modulo $U$, $w$ increases the rational rank by one. The rank-zero through rank-three enumeration always finds a usable pair of lanes. The absence of such a pair would stop the verifier with an error.

## The saturation issue

Let $R$ be the matrix of the actual independent rows chosen along a path, including the new $w$, and write $D$ for the gcd of its maximal minors. The row lattice has index $D$ in its saturation (Smith normal form). If $p\nmid D$, its $p$-primary character kills the whole saturation. If $p\mid D$, that implication can fail. We analyze this additional branch *before* skipping a repeated saturated subspace or applying its endpoint comparisons. For rank at most three, and also if $p^2\mid D$ at rank four, we retain $p$ for a separate full test of the original system. At rank four with $v_p(D)=1$, the additional family is small enough to check explicitly.

The saturated branch can be memoized by its rational subspace: all character comparisons and all identifications in that branch use the saturation. To recognize its finite collection of physical containments we row-reduce modulo the prime 65,521. Every physical difference row has squared norm at most 40 in five coordinates, verified directly for all support pairs, and each comparison has squared norm at most two. By Hadamard every minor of size at most five, including after appending any tested difference or comparison, has magnitude at most $40^{5/2}<65{,}521$. Hence reduction preserves every rank used here. The test employs exact integers for every index $D$. It keeps a rank-four torsion branch even when the corresponding *saturated* branch already violates a comparison.

## One free phase, including the torsion coset

For a four-row $R$, let $h$ be its column of signed four-minors divided by $D$. This is a primitive generator of the integer kernel. Characters that kill the saturation have the form $t_i=T^{h_i}$, since the quotient is infinite cyclic. Substitute this expression in the lane differences. After a common monomial shift these are integer polynomials of degree at most the width of the physical exponents $m\cdot h$. If a line reaches this check, the verifier confirms that at least one polynomial is nonzero whenever the moment tests leave any candidate prime. For such a prime it tests every $T$ of order $p^s$ with $\varphi(p^s)$ at most this width. A single primitive generator represents each order by Galois symmetry. The trivial character is inadmissible: every retained row has at least one pair of equal quinary labels, hence at least one comparison. All exact tests compare the integer coefficients across each $p$-term packet, as above, and check every comparison.

Here is the exceptional case $p\mid D$, $v_p(D)=1$. Choose $j$ with $p\nmid h_j$. Given any character killing the four physical rows, choose the unique $p$-primary $T$ with $T^{h_j}=t_j$. The quotient phases $s_i=t_i/T^{h_i}$ satisfy $s_j=1$ and the same four row equations. Deleting column $j$ gives a square matrix of determinant $\pm D h_j$. Its adjugate shows each $s_i$ has order dividing $p$. Writing $s_i=\xi^{b_i}$ with $\xi$ primitive of order $p$, we have $b_j=0$ and $Rb=0$ modulo $p$. The deleted matrix has rank three modulo $p$, as its determinant has valuation one. The trivial $b$ gives the saturated case, and a single projective nonzero $b$ covers the rest by Galois conjugacy. All these automorphisms fix the quinary field.

It remains to check $t_i=\xi^{b_i}T^{h_i}$. If some $e\in E$ has $e\cdot h=0$ and $e\cdot b=0\bmod p$, the whole coset is impossible. Otherwise test $T=\xi^s$ for $0\le s<p$. At a larger order $p^k$, use one fixed primitive generator $\omega$ and test the exponents
$$
 s h_i+p^{k-1}b_i \pmod {p^k},\qquad 1\le s<p.
$$
These cover all free phases of order $p^k$ up to automorphisms fixing $\xi=\omega^{p^{k-1}}$: every unit exponent can be multiplied by a unit congruent to one modulo $p$ to obtain its chosen representative $s$.

Over $\mathbb Q(\xi)$ the degree of $T$ is $p^{k-1}$. Let $W$ be the larger of the physical exponent width and $\max_{e\in E}|e\cdot h|$. Test through the first $k$ with $p^{k-1}>W$, **including that order**. At such an order a nonzero twisted polynomial of degree bounded by the width cannot vanish. If all twisted polynomials vanish identically, all comparisons away from the already excluded persistent collisions hold at this test order: a coincidence would force $p^{k-1}\mid e\cdot h$, hence $e\cdot h=0$ and then $e\cdot b=0\bmod p$. The extra test therefore detects even an identically vanishing system. A failed necessary moment on $h\bmod p$ can discard all the larger orders together.

## The remaining systems

At the exceptions deferred above we return to the full original system for $(q,y,p)$. The [single-prime character recursion](seven.md) translates each equation and uses an exact basis of the lattice generated by the exponent differences and outstanding comparisons. For the first $p$-digit it tests the exact-order case by the cyclotomic packet equalities. At higher orders each first-digit subsum must vanish separately, and endpoint comparisons differing in that digit are already settled. This strictly decreases the sum of the within-equation pair counts plus the number of outstanding comparisons. The generated-lattice coordinates matter when a restriction lowers the effective order. The [accelerated first-digit screen](auxiliary_forms.cpp) intersects the projective directions with the necessary linear and quadratic moments. A zero-total equation with a single term of one sign forces all its phases equal by equality in the triangle inequality. The earlier [trace and augmentation tests](three-five-orders.md) provide additional necessary conditions.

| Quinary order | Projected rows | Original systems rechecked at 11 | At 13 | At 17 | At 19 |
|---:|---:|---:|---:|---:|---:|
| 5 | 16 | 10 | 0 | 0 | 0 |
| 25 | 598 | 130 | 38 | 6 | 3 |

Every entry was excluded, and no other auxiliary prime remained. This completes both unrestricted exponents of the theorem. The computation concerns the fixed quinary axis; it leaves other small prime pairs and the general odd-order conjecture open.

Run `python3 quinary_companions.py -j 4` with assertions enabled. The [driver](quinary_companions.py) requires the [flat and torsion verifier](auxiliary_flats.cpp), [character screen](auxiliary_forms.cpp), [cutoff projection enumeration](quinary_cutoff.cpp) and the signed Python helpers of the [quinary cutoff](quinary-cutoff.md). Use Python 3.9+ and a C++17 compiler supporting signed 128-bit integers, on a Unix host with 32-bit C integers. This is a written computer-assisted proof.
