# The inner sides of a rotation-fixed three-pentagon patch

Consider a positive side length n and an actual marked class fixed by a nonidentity three-cycle in the A197988 registration. A rim face shares at least one boundary edge with the exterior. Retain its directed edges whose two endpoints lie strictly inside the outer rim. These edges form an ordered path along the face between two consecutive radial spoke tips. The path can have length zero. Summing its length over the rim faces gives exactly 6(n−1).

The preceding shell theorem gives 3n distinct rim faces, one for each cubic boundary vertex. The outer contact of a face is one consecutive interval of two or three edges. The three intervals of length three are the corners. The three pentagons are also on the rim. These two triples are orbits of the physical order-three rotation, so they coincide or are disjoint. If a face has f edges and its outer contact has k edges, two further edges are the incident spokes, and the inner path has length f−k−2. Its darts exhaust the retained darts of that face. Thus the numbers of rim faces with inner paths of lengths zero, one, and two, respectively, are

| Positions of the pentagons | Length zero | Length one | Length two |
|---|---:|---:|---:|
| At the three corners | 3 | 0 | 3n−3 |
| Away from the corners | 0 | 6 | 3n−6 |

At n=1 only the first row occurs. All paths then have length zero.

For n≥2, let a corner pentagon have a zero-length path. The next outer interval after this corner is short. At the cubic inner spoke tip the two non-spoke darts are exchanged when the order of faces passes through the empty sector. Consequently an actual inner edge occurs in both directions on the rim faces. Its orbit contains three distinct unoriented edges. Indeed an order-three permutation preserving a two-element dart set would fix a member of that set; a physical automorphism fixing a dart in a connected oriented map is the identity. If U is the number of distinct unoriented inner edges and D counts those occurring in both directions, then

$$U+D=6(n-1),\qquad D\geq 3,\qquad U\leq 6(n-1)-3.$$

The first equality holds in both rows. The inequalities require a corner pentagon and n≥2. In particular, at n=2 in the first row all three inner edges occur in both directions. In the second row no such conclusion is claimed here.

The ordered paths, their multiplicities, and the action on actual pairs of darts are formalized in the accompanying Lean modules. Reconstruction of an entire filling from a boundary phase is a further step in the registered fixed-mark count. The geometric enumeration and its precedents are discussed in the [earlier exact counting argument](https://github.com/Mapika/open-math-agents/blob/e7c1ac894f93590970977ef5fb1615cc351afaf7/research/three-pentagon-nanocones/exact.md).
