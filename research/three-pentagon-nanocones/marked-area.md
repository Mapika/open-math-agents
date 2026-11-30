# Counting the deep hexagons from the marked boundary

Consider a three-pentagon patch of side length $n>0$ with a marking fixed by a three-cycle of its sides. Read one side according to either orientation of the registered boundary word. Number its cubic exterior vertices from $0$ to $n-1$. Let $r$ be the position where the pentagon starts, and $H$ the number of bounded faces with no edge on the outer boundary. Then
$$
2H=(n-1)(n-2)+2(r+1)(n-1-r).
$$
When the pentagon is at the last cubic vertex, the two turns coincide and $H=(n-1)(n-2)/2$. At $n=1$ the sole position is $r=0$ and $H=0$. The named formal theorem applies to each registered fixed coset, exterior anchor and admissible orientation. [PhysicalArea.lean](PhysicalArea.lean)

The same pentagon position recurs on each of the three sides. A long gap between cubic vertices contributes a sixty-degree turn, as does a pentagon. This gives successive straight segments of lengths $p=r+1$ and $q=n-1-r$, repeated three times. Each receiving spoke is counted once, including when two spokes end at the same interior vertex. The sum of signed determinants along one straight segment telescopes to its length times the determinant of its initial position and direction. Combining the three pairs of segments gives $p^2+4pq+q^2$ unit triangles. The interior Euler relation gives $2H=p^2+4pq+q^2+2-3n$. This argument works when $q=0$. [Spoke counting](OrderedSpokes.lean) · [Three-side calculation](ThreeRows.lean)

Brinkmann and Van Cleemput classify the underlying nanocones. Earlier work of Brinkmann, Graver and Justus treats the determination of face numbers by boundary data in regular and disordered patches. The [geometric phase proof](flat-dual.md) gives the formula through a developed triangular disk and reconstructs the marked filling. The present formal result derives the count directly from the registered darts and their order. Construction of a map at each phase and uniqueness of its isomorphism class are separate parts of the written reconstruction. [Brinkmann, Graver and Justus](https://doi.org/10.1007/s10910-008-9403-6) · [Kernel replay](marked-area-replay.sh)
