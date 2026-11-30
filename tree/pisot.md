# The limiting ratio of the Shallit sequence S(3,8) lies outside the Pisot set

Put $u_0=3$, $u_1=8$, and $u_{n+2}=\lfloor u_{n+1}^2/u_n\rfloor+1$. The successive ratios increase. Writing $a=u_{6000}$ and $b=u_{6001}$, the **entire closed interval** $[b/a,(b+1)/a]$ contains no Pisot number. This test excludes all algebraic degrees. The companion Salem argument is required to infer nonrecurrence. This uses the integer Taylor coefficient approach to Pisot intervals due to Dufresnoy, Pisot and Boyd. The short implementation below derives its bounds directly from Schwarz's lemma. [Boyd's interval algorithm](https://doi.org/10.1090/S0025-5718-1978-0491587-8) · [Boyd's Shallit problem](https://doi.org/10.1093/oso/9780198536680.003.0025)

The ratio increment at index $j$ is positive and at most $1/u_{j+1}$. Since all ratios are at least $8/3$, the increments from $j=n$ onwards sum to at most $1/((8/3-1)u_n)<1/u_n$. Thus the ratios have a limit in the stated interval. Its reciprocal interval is $I=[a/(b+1),a/b]$. Direct interval arithmetic gives $2.7899<1/p<2.7900$ and $3<p+1/p<4$ for every $p\in I$.

Suppose that $1/p$ is Pisot with monic irreducible integer polynomial $P$. The constant coefficient is nonzero. Put $P^*(z)=z^{\deg P}P(1/z)$ and choose the sign in $f=\pm P/P^*$ so $f(0)>0$. Its Taylor coefficients $f_i$ are integers since $P^*(0)=1$. Its only possible pole in the closed unit disk is at $p$. If $P(p)=0$, then $P$ and $P^*$ share an irreducible factor and are proportional. Inversion permutes the conjugates. Since all except $1/p$ have modulus less than one, the only other conjugate can be $p$. Then $p+1/p$ would be an integer. This has been excluded. Thus $f$ has a genuine simple pole at $p$. On the unit circle its modulus is one. Consequently
$$ g(z)=\frac{p-z}{1-pz}f(z) $$
is analytic in the disk and bounded there in modulus by one. Its Taylor coefficients are real. If $f_0=1$, $f_1=0$, then $g(0)=p$, $g'(0)=p^2-1$. Equality in the Schwarz–Pick derivative inequality, with that sign, forces $g=(p-z)/(1-pz)$ and forces $f=1$, contrary to its pole. This is the single exceptional prefix discarded explicitly in the algorithm.

## Integer coefficient bounds

For any real Schur function $h$ (analytic, bounded by one, real Taylor coefficients), write $t=h(0)$. If $|t|<1$, Schwarz's lemma gives another such function $h_1$ with $h=(t+zh_1)/(1+tz h_1)$. If $|t|=1$, the function is constant. The following procedure tests both endpoints before a strict interior step.

Represent $f=(A+Bh)/(C+Dh)$ using real polynomials. Initially $(A,B,C,D)=(0,1-pz,p-z,0)$ and $h=g$. After $n$ transformations, $C(0)=p$, $D(0)=0$ and $BC-AD$ vanishes to order $n$ with leading coefficient $p^2 R$, where $R>0$ (initially $1/p$). It follows by subtracting $A/C$ that coefficient $f_n$ equals $m+Rt$, where $m=[z^n]A/C$. All previous coefficients equal those of $A/C$, hence
$$m=\big(A_n-\sum_{i=1}^{n}C_i f_{n-i}\big)/p.$$
Enumerate every integer in $[m-R,m+R]$, imposing $f_0\ge1$. For each candidate $j$ take $t=(j-m)/R$. In an interior step the new quadruple is
$$(A+tB,\ z(B+tA),\ C+tD,\ z(D+tC)),$$
and the new radius is $R(1-t^2)$, as follows by expanding the new determinant. For an outward-rounded interval calculation the candidate is discarded only if $|t|>1$ throughout its enclosure, or if it is the explicit Schwarz–Pick exception. Every continued candidate satisfies a strict enclosure $|t|<1$. If an unhandled equality or an inconclusive endpoint appeared, the computation would fail. Each branch carries necessary conditions only, so finding no branch suffices.

## Computation

Run `python3 certificate.py` with python-flint 0.8.0 and assertions enabled. It calculates the ratio bounds by exact integer division and uses 6000-bit outward-rounded Arb arithmetic on the whole reciprocal interval. At every node the integer loop starts at the ceiling of a lower enclosure of $m-R$ and ends at the floor of an upper enclosure of $m+R$. Thus interval dependency can add branches but cannot omit a valid one. The maximum-length assertion aborts a live branch and the printed summary occurs only on complete exhaustion. The nonempty nodes peak at 4,583 at depth 18. The numbers at lengths 61 through 68 are 10, 5, 3, 2, 2, 2, 1, 0. Every putative Pisot polynomial provides integer coefficients at every length. This proves the claimed exclusion.
