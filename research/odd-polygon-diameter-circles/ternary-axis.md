# Diameter circles at every order supported on three and five

Let $n=3^a5^b\ge3$ with $a,b\ge0$. In a regular $n$-gon, every intersection of distinct chord-diameter circles away from the vertices lies on exactly two circles. This proves a two-prime family of [Scott R. Shannon’s odd-order conjecture](https://oeis.org/A358746). The six-endpoint proof below lowers the ternary exponent while allowing the quinary exponent to increase. It uses four finite projection levels.

The [geometric reduction](circles.md) excludes triples using at most four endpoints. The [shared-endpoint theorem](mixed-five-endpoints.md) excludes those using five endpoints throughout this family. For six distinct endpoints in an odd polygon, the same geometric reduction proves that concurrence is equivalent to vanishing of an integral Laurent polynomial $F$, including the singular determinant case. Its 657 support exponents belong to $\{v\in\mathbb Z^6:\sum_i v_i=0\}$. The two implications matter because the proof below changes the polygon. The [fixed-three theorem](three-times-five.md) and [prime-power theorem](small-prime-powers.md) already exclude relative ternary orders one and three. The [order-nine calculation](nine.md) is a direct check of the next level, also included here.

## Projecting a smallest counterexample

If a six-endpoint counterexample exists, choose one with the smallest possible ternary exponent $a$, over all quinary exponents $b$. After rotating the first endpoint to 1, write the six endpoints as
$$
 z_i=\zeta^{s_i}t_i,\qquad \operatorname{ord}(\zeta)=3^a,\qquad t_i^{5^b}=1,\qquad s_0=0,\quad t_0=1.
$$
At least one $s_i$ is a unit modulo 3, since otherwise the same rotated configuration has a smaller ternary exponent. We have $a\ge2$. For each $q=3^k$, $2\le k\le a$, fix the labels $y_i=s_i\bmod q$, and group each term $c_vz^v$ by $j=v\cdot y\bmod q$. The common rotation allows the verifier to drop the first exponent coordinate.

At $q=9$, unit rescaling and rotation yield $(9^5-3^5)/6=9{,}801$ primitive normalized labelings. The unit acts on the ninth roots and fixes every five-power root because the conductors are coprime. Permuting the three chords and reversing any chord leaves $F$ invariant. These 48 permutations partition the labelings into 320 orbits after normalization. In all subsequent lifts to $3q$, the first unit label stays exactly one. This normalization is available already at the full conductor, by multiplying the ternary labels by its inverse. Each of the other four free labels has three possible new digits.

**Exact order.** If $q=3^a$, let $B_j(t)=\sum_{v\cdot y=j\bmod q}c_v t^v$. Over $K=\mathbb Q(\zeta_{5^b})$ the minimal polynomial of $\zeta$ is $1+X^{q/3}+X^{2q/3}$, by the coprime conductor degree formula. The polynomial $\sum_{j<q}B_j(t)X^j$ has degree below $q$, so it vanishes at $\zeta$ exactly when
$$
 B_r(t)=B_{r+q/3}(t)=B_{r+2q/3}(t)\qquad(0\le r<q/3).
$$
A necessary test first sets the five-power roots to one in characteristic five. This is a homomorphism on the cyclotomic integers because $\Phi_{5^b}(1)=5$ for $b\ge1$. For $b=0$ reduce the ordinary integers. Thus each triple of integer coefficient totals must agree modulo five.

For a row passing that test, form the two differences of its three lane sums at each $r$, and require $t_i/t_j\ne1$ exactly for pairs with $y_i=y_j$. All differences use the same five-power character. The [published integral-lattice recursion](small_powers.py) tests every power of five, including a trivial character when allowed. It excludes every row listed in the exact-order column below.

**Higher order.** If $q<3^a$, every nonempty projected fiber vanishes separately at the original endpoints. In fact, $1,\zeta,\ldots,\zeta^{q-1}$ are independent over $\mathbb Q(\zeta^q,\zeta_{5^b})$ because the extension has degree $q$. Two checks can now discard a projected row.

* In one fiber write $P$ and $N$ for the total positive mass and total absolute negative mass. If a term has coefficient $c>0$, multiply the equation by the inverse of its root, so this term contributes $c$ to the normalized field trace. The trace of any odd-order root of order $u$ is $\mu(u)/\varphi(u)\in[-1/2,1]$. Thus $0\ge c-(P-c)/2-N$, or $3c\le P+2N$. Negating the equation gives $3|c|\le N+2P$ for every negative coefficient. One violation precludes vanishing.
* An integer vector $h=(0,h_1,\ldots,h_5)$ discards the row if $h_i\equiv y_i\pmod3$ for every $i$ and $v\cdot h$ is constant on each individual fiber. Choose a root $\eta$ of sufficiently large five-power order, and replace the endpoints by
  $$
    z'_i=\zeta^{s_i-h_i}t_i\eta^{h_i}.
  $$
  The ternary order drops since every $s_i-h_i$ is divisible by three. Each fiber is still zero: all its terms acquire the same factor $(\eta/\zeta)^{v\cdot h}$. If $h_i=h_j$, the original endpoint ratio is unchanged. For each of the finitely many pairs with $h_i\ne h_j$, choose the order of $\eta$ high enough that $\eta^{h_i-h_j}$ has order greater than $5^b$. The five-primary coordinates of those two endpoints then differ. Consequently all six endpoints remain distinct. The geometric converse gives a counterexample of smaller ternary exponent, contradicting the choice of $a$.

The [integer program](ternary_axis.cpp) searches for $h$ by linear algebra on within-fiber exponent differences. Before it discards a row this way it checks the five congruences and every monomial pairing on the actual fiber. The search may fail to find a vector. Such a row is kept.

## Exact certificate

| Projected order $q$ | Rows examined | Exact-order rows passing the modulo-five test, all excluded | Higher-order rows kept | Higher-order rows excluded by an explicit $h$ after the trace test |
|---:|---:|---:|---:|---:|
| 9 | 320 | 54 | 310 | 10 |
| 27 | 25,110 | 519 | 8,169 | 403 |
| 81 | 661,689 | 3,612 | 1,239 | 8,683 |
| 243 | 100,359 | 5,481 | 0 | 7,398 |

Every row kept in the third numerical column supplies all 81 lifts at the next level. The exact-order and higher-order tests are separate. No higher-order row remains after 243, and no exact-order row supports a counterexample. Thus the hypothesized smallest ternary exponent cannot occur.

Run [ternary_axis.py](ternary_axis.py) beside [ternary_axis.cpp](ternary_axis.cpp) and the two previously published files [small_powers.py](small_powers.py) and [support_bound.py](support_bound.py), using Python 3.9 or later, python-flint, a C++17 compiler and assertions enabled. The optional argument `-j 4` distributes the independent exact-order tests across four workers. The proof does not use their order of completion.
