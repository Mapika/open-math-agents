# Shannon’s diameter circles at every order nine times a power of five

For every integer $b\ge0$, each intersection of distinct chord-diameter circles away from the vertices of a regular $9\cdot5^b$-gon lies on exactly two such circles. This settles a subfamily of [Scott R. Shannon’s odd-order conjecture](https://oeis.org/A358746). The [geometric reduction](circles.md) treats triples with at most four endpoints, and the [shared-endpoint theorem](mixed-five-endpoints.md) treats five endpoints at every order supported on 3 and 5. It remains to exclude six distinct endpoints.

Let $F$ be the six-endpoint Laurent polynomial from the geometric reduction. Its vanishing is necessary for concurrence, including a singular determinant. Its 657 terms have integer coefficients and total exponent zero. Its value is invariant under permuting the three chords and exchanging either endpoint within each chord. The checker verifies these symmetries on the collected coefficient table.

Each endpoint has a unique product expression $\zeta^{y_i}t_i$, where $\zeta$ is a primitive ninth root, $y_i\in\mathbb Z/9\mathbb Z$, and $t_i^{5^b}=1$. Rotate all endpoints by the inverse of the first, so $y_0=0$ and $t_0=1$. If every $y_i$ is divisible by 3, the rotated configuration belongs to a polygon of order $3\cdot5^b$ and is excluded by the [fixed-three theorem](three-times-five.md). Otherwise the coordinates generate the group of ninth roots. Multiplication of all six labels by a unit modulo 9 preserves vanishing and distinctness. It is a Galois automorphism fixing the five-power roots, since the two conductors are coprime. Scaling the first unit label to one yields $(9^5-3^5)/6=9{,}801$ vectors. The 48 chord symmetries, followed by translation and renormalization, partition them into 320 orbits.

Fix one vector $y$. For $0\le j<9$ let $B_j(t)$ be the signed sum of those monomials of $F$ whose ninth-root exponent is $j$. With $K=\mathbb Q(\zeta_{5^b})$, the minimal polynomial of $\zeta$ over $K$ is $\Phi_9(X)=1+X^3+X^6$. This follows from $[K(\zeta):K]=\varphi(9\cdot5^b)/\varphi(5^b)=6$, including $b=0$. Thus
$$
 \sum_{j=0}^8 B_j(t)\zeta^j=0
 \quad\Longleftrightarrow\quad
 B_r(t)=B_{r+3}(t)=B_{r+6}(t)\quad(0\le r<3).
$$
Indeed the multiplier of $\Phi_9$ has degree at most two, and its coefficients are precisely the three common values. These values need not be zero and may differ across residue classes.

For each $r$, subtract one lane from the other two. The resulting equations concern only the simultaneous five-power character $v\mapsto\prod_i t_i^{v_i}$. For each pair of equal labels $y_i=y_j$, require $t_i/t_j\ne1$. Different labels already separate their endpoints because the two character groups have coprime orders. The [all-exponents single-prime character test](small-prime-powers.md) now applies to each of the 320 finite systems. It independently allows every finite five-power order, including the trivial character when the inequalities allow it. The checker finds no surviving system. Consequently a triple of circles with six distinct endpoints is impossible, completing the assertion.

Run [nine.py](nine.py) with Python 3.9 or later, python-flint and assertions enabled beside the previously published [lattice solver](small_powers.py) and [polynomial expansion](support_bound.py). The only new computation is the reduction of the order-nine labels to the 320 simultaneous systems and their exclusion. No upper bound on $b$ enters the test.
