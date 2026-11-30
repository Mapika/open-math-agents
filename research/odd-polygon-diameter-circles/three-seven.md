# Shannon’s diameter circles at orders supported on three and seven

For every $n=3^a7^b\ge3$, a point away from the vertices of a regular $n$-gon lies on at most two circles having polygon chords as diameters. This is a subfamily of [Scott R. Shannon’s odd-order conjecture](https://oeis.org/A358746). The [geometric reduction](circles.md) covers configurations on at most four endpoints, and the [binary proof](all-five.md) excludes five endpoints at every odd order. Here we exclude the six-distinct-endpoint configuration.

We use the 657-term signed Laurent polynomial $F$ and its geometric equivalence for six distinct odd-order endpoints from the reduction. The [ternary projection proof](ternary-axis.md) previously treated orders $3^a5^b$. Its higher-order tests remain valid with any fixed odd companion prime $p\ne3$ in place of five. Indeed, its anchored trace inequality uses only oddness. Its other test exhibits an integer vector $h$ with $h_i\equiv y_i\pmod3$ and with $v\cdot h$ constant on each separately vanishing projected fiber. Multiplying endpoint $i$ by $(\eta/\zeta)^{h_i}$, where $\zeta$ is the original primitive ternary root and $\eta$ has sufficiently high $p$-power order, lowers the ternary exponent. Endpoint separation is unchanged when $h_i=h_j$; when $h_i\ne h_j$, choose $\eta$ so that $\eta^{h_i-h_j}$ has order greater than the original $p$-power order. Hence exactly the same set of higher-order rows can be discarded in a counterexample chosen with smallest ternary exponent.

For an exact ternary order $q=3^k$, $k\ge1$, rotate the first endpoint to one and write the remaining endpoints as $\zeta^{y_i}t_i$, with $t_i$ of $p$-power order. Put
$$
 B_j(t)=\sum_{v\cdot y=j\bmod q}c_v t^v,\qquad S_j=B_j(1).
$$
The primitive ternary root has minimal polynomial $1+X^{q/3}+X^{2q/3}$ over the field of the $p$-power roots by the coprime conductor degree formula. Thus for each $r<q/3$ we must have $B_r(t)=B_{r+q/3}(t)=B_{r+2q/3}(t)$. Reducing the cyclotomic integers of the $p$-power field by sending the roots to one in characteristic $p$ shows that the three integer totals are congruent modulo $p$; if all $t_i=1$, ordinary reduction suffices.

For each projected row on the previous ternary tree, compute the gcd of all differences $S_j-S_{j\bmod(q/3)}$. At $q=9,27,81,243$, **every nonzero gcd has only 2 and 3 as prime factors**. Consequently every prime $p\ge5$ selects the same exact-order rows, namely those where the integer totals in each triple are equal. The [gcd verifier](ternary_totals.cpp) recomputes the totals for each individual row and checks that these zero-gcd rows agree entry by entry with the earlier selected list.

| Exact ternary order | Rows on the projection tree | Rows passed to the seven-primary test | Higher-order rows retained |
|---:|---:|---:|---:|
| 9 | 320 | 54 | 310 |
| 27 | 25,110 | 519 | 8,169 |
| 81 | 661,689 | 3,612 | 1,239 |
| 243 | 100,359 | 5,481 | 0 |

Now take $p=7$. At each selected row the [all-exponents single-prime verifier](small_powers.py) tests the two exact lane differences per $r$ on a single common seven-primary character. It imposes the inequality $t_i\ne t_j$ whenever $y_i=y_j$; distinct ternary labels already distinguish endpoints. The first nontrivial ternary order $q=3$ separately gives 13 chord-symmetry classes, all of which are tested directly, with no gcd filter. The [driver](three_seven.py) excludes every one of the $13+54+519+3{,}612+5{,}481=9{,}679$ systems at every seven-primary exponent, including zero. Trivial ternary component is the [known seven-power theorem](seven.md). No row survives to a ternary order above 243, so this proves the assertion.

Run `python3 three_seven.py -j 4` with Python 3.9 or later, python-flint, a C++17 compiler and assertions enabled. It uses [ternary_totals.cpp](ternary_totals.cpp) and the unchanged signed helpers [ternary_axis.py](ternary_axis.py), [ternary_axis.cpp](ternary_axis.cpp), [small_powers.py](small_powers.py) and [support_bound.py](support_bound.py). The gcd computation is uniform in $p\ge5$. The final character test in this certificate is specific to seven.
