# Removing the central cell of a fully symmetric polycube

Let $a(n)$ count face-connected $n$-cell subsets of the integer cubic lattice invariant under every signed coordinate permutation. The origin is fixed, and each set is counted once. For every $m\equiv2,4\pmod 6$, the difference $a(m)-a(m+1)$ counts exactly the $m$-cell polycubes missing the six neighbors of the origin. In particular two infinite residue classes of von Brömssen's conjecture hold. The comparison is strict for $m\equiv2\pmod6, m\ge44$, and for $m\equiv4\pmod6, m\ge88$. It is also strict at 20 and 76. [A377334](https://oeis.org/A377334) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/89061).

## Chamber connectivity

Represent a signed-permutation orbit by its unique point $x\ge y\ge z\ge0$. In the closed chamber, use ordinary unit face steps. Sorting the absolute coordinates takes each physical step to a chamber step: changing one absolute coordinate from $t$ to $t+1$ increments the first occurrence of $t$ in the sorted list, and decreasing it decrements the last occurrence. Thus a connected invariant set has connected chamber representatives. It also meets all three walls $x=y, y=z, z=0$. For the sign wall, if no coordinate is zero its sign cannot change along a physical path; reflecting one coordinate contradicts connectivity. For the first tie wall, if the largest absolute coordinate is unique everywhere its index cannot change in a single step, hence cannot change anywhere, contradicting coordinate permutations. The same argument with the smallest absolute coordinate proves the other tie wall.

Conversely a nonempty connected set of chamber representatives meeting all three walls has connected orbit union. All its cells lie in one physical component. The two adjacent transpositions and the last-coordinate sign change individually fix points on the respective walls, so each preserves that component. They generate all signed permutations, and their images of the representatives exhaust the full union.

Every noncentral orbit has size divisible by six except the positive diagonal orbits $(t,t,t)$, of size eight. Indeed all other orbit sizes are $6,12,24,48$, according to coordinate multiplicities and zero coordinates. Every even-size invariant set therefore omits the origin, while every odd-size invariant set contains it. If $m\equiv2,4\pmod6$, a polycube of size $m+1$ has at least one positive diagonal orbit. Its origin is a leaf in the chamber, with sole neighbor $(1,0,0)$. Removing this leaf preserves chamber connectivity, both tie walls still meet the positive diagonal, and the zero-coordinate wall still meets $(1,0,0)$. The remaining $m$ cells are face-connected by the converse. Adding the origin to a connected even set containing $(1,0,0)$ reverses this operation, proving the difference identity. These counts are finite: reflection in one coordinate gives a physical path from coordinate $R$ to $-R$ of at most $n-1$ steps in a connected $n$-cell set.

## Explicit strict comparisons

The following strings denote individual sorted orbit representatives; for example $210=(2,1,0)$. In each case the listed chamber set is connected and meets the three walls, and it omits $100$.

| Size | Representatives |
| --- | --- |
| 20 | 110,111 |
| 44 | 110,111,210 |
| 50 | 110,111,210,200 |
| 76 | 110,111,211,221,222 |
| 88 | 110,111,211,221,222,220 |
| 94 | 200,210,211,111,221,222 |

One may append $300,400,\ldots,(s,0,0)$ successively to either the size-50 or size-94 set, increasing the size by six at each step. This proves the strict inequalities claimed. Von Brömssen's original table also shows equality at $m=38,82$, so both eventual cutoffs are sharp within their residue classes. The comparisons with $m\equiv0\pmod6$ and those with even $n=m+1$ are outside the deletion argument.
