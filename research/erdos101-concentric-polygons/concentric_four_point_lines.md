# Four-point lines of two concentric regular polygons

Let the vertices of regular polygons of orders $m,n\ge 3$ lie on two concentric circles of different positive radii. The polygons may have any relative rotation. Write $g=\gcd(m,n)$. There are at most three common rotation orbits of noncentral four-point lines, hence at most $3g$ such lines. There are at most $g/2$ additional four-point lines through the centre, all absent if either order is odd. The bound $7g/2$ is sharp for every pair $m=n=30k$ with aligned polygons and a suitable radius ratio. If $30\nmid g$, there are at most two noncentral orbits. In particular two aligned regular 30-gons can determine exactly 105 four-point lines.

This is a special configuration in [Erdős 101](https://www.erdosproblems.com/101). Every line meets each participating circle in at most two points. Thus the no-five-collinear condition is automatic. The unrestricted Erdős problem remains open. Our argument derives a finite multiplicity classification and its geometric application from Myerson’s trigonometric identities.

## Multiplicity of a sine quotient

Put $s(t)=\sin(\pi t)$. For $0<r<1$, consider representations $r=s(a)/s(b)$ with rational $0<a<b<1/2$. There are at most three. Precisely five values of $r$ have three representations, given by the following rows. Each entry lists $(30a,30b)$.

| First representation | Second representation | Third representation |
|---|---|---|
| (1, 2) | (4, 9) | (5, 14) |
| (2, 3) | (5, 8) | (7, 14) |
| (2, 5) | (3, 8) | (4, 13) |
| (3, 5) | (5, 9) | (6, 12) |
| (4, 5) | (8, 11) | (9, 14) |

For the proof, two different representations give a nontrivial equality $s(a)s(d)=s(c)s(b)$. Indeed, if the two unordered pairs of factors agree, injectivity of $s$ on this interval gives either identical representations or the excluded ratio one. After rearrangement the smallest and largest angles lie on one side of the equality. [Myerson’s classification](https://researchers.mq.edu.au/en/publications/rational-products-of-sines-of-rational-angles/), given explicitly in [Coolsaet, Theorem 3.1 and Table 1](https://backoffice.biblio.ugent.be/download/8547885/8612776), has two consequences. In a sporadic identity each reduced denominator divides 420. In every remaining nontrivial identity the four entries, up to taking the absolute sine and folding angles into the first quadrant, are

$$
1/6,\quad t,\quad t/2,\quad 1/2-t/2.
$$

Folding $u$ uses $u\mapsto\pm u\pmod 1$ and preserves its denominator. If any of the three variable entries has denominator dividing an even integer $D$, all four denominators divide $2D$ provided $6\mid D$. For the entry $t$ this follows by halving. For either of the other entries it follows by recovering $t/2$ up to sign and possibly translation by $1/2$.

Call a representation anchored if one of its two entries is $1/6$. Since $s$ is strictly increasing, a fixed quotient has at most one anchored numerator and at most one anchored denominator. Suppose that at least three representations exist. If two are unanchored, the identity between them must be sporadic, providing a representation whose two denominators divide 420. Otherwise at least two are anchored. The identity between those two contains two occurrences of $1/6$. It is sporadic or else one occurrence is in a variable position. In the latter case the variable-denominator observation with $D=6$ gives denominators dividing 12. In either case there is a seed representation whose two denominators divide 420. In an identity between the seed and any other representation, a seed entry different from $1/6$ must be in a variable position if the identity is generic. Thus every entry of every representation has denominator dividing 840.

It remains to check the finite grid. The [exact verifier](concentric_chord_ratios.py) enumerates all 87,571 pairs $1\le i<j<420$. Write $z=\exp(\pi i/840)$. For an upper bound it evaluates $(z^i-z^{-i})/(z^j-z^{-j})$ at certified primitive 1680th roots in two prime fields. Every equality in the complex cyclotomic field persists in these fields, since the primitive roots annihilate the same cyclotomic polynomial and every denominator is nonzero. Hence reduction can only coalesce groups. The largest resulting groups have size three and the only five groups of this size are in the table. For the reverse inclusion the verifier multiplies out each claimed cross-product in $\mathbb Z[Z]/(Z^{1680}-1)$, then checks zero remainder upon division by $\Phi_{1680}$. No floating-point comparisons enter either direction.

## From ratios to lines

Let $R>r_0>0$ be the two radii and $r=r_0/R$. A noncentral chord in a regular $m$-gon has a unique step $k$ in $1\le k<m/2$, the shorter angular separation between its endpoints in units of $2\pi/m$. Its distance from the centre is $R\cos(\pi k/m)=R s(1/2-k/m)$. Thus a shared noncentral chord line gives one of the representations above with $a=1/2-k/m$, $b=1/2-l/n$.

For fixed $k$, the directions of the unit normals pointing from the centre toward the lines form a rotated copy of the group of $m$-th roots of unity. In complex coordinates the normals have arguments $\phi_m+\pi k/m+2\pi j/m$, where $\phi_m$ is the polygon phase. For the second polygon the corresponding directions form a rotated copy of the $n$-th roots. These sets are disjoint or intersect in a coset of the $g$-th roots. Each matched normal gives one shared line, since both positive offsets agree. Hence a matching pair of steps contributes zero or exactly $g$ lines. Distinct pairs have distinct offsets by strict monotonicity. For all five triple families, the least common multiple of the denominators of the three outer steps $1/2-a$ is 30 and the corresponding inner least common multiple is also 30. This proves the asserted restriction on $g$.

A central chord requires opposite vertices, so both orders must be even. Their oriented radial directions then intersect in zero or $g$ points, and identifying antipodal directions gives zero or $g/2$ common diameters. For equality, take two aligned polygons of the same order $30k$, with radius ratio $s(1/10)/s(1/6)$. The fourth row gives the outer and inner chord steps $(12k,10k),(10k,6k),(9k,3k)$. The two steps in each pair have the same parity, so their outward normal cosets agree. All three contribute $30k$ noncentral lines and there are another $15k$ common diameters.

The regular polygon literature includes the [double-polygon configurations of Lin et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC5735220/) in their classification of sets with few ordinary circles. [Beukers and Smyth](https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf) give a general torsion-point bound and [Fu](https://doi.org/10.1007/s10801-022-01134-1) classifies projectively equivalent subsets of roots of unity. Myerson’s full identity classification supplies the prior arithmetic input to the sharp orbit count here.
