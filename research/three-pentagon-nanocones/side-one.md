# A 24-dart model for every side-one three-pentagon nanocone

The side-one boundary word is $(2,2,3)^3$. Every patch allowed by the A197988 registration with this boundary admits an orientation-preserving dart isomorphism to the same map. Its outer face is a nonagon. The three cubic boundary vertices are joined to one interior cubic vertex, so its three inner faces are pentagons. The map has 10 vertices, 12 edges, and 24 darts. Consequently the registered quotient has cardinality 1 and the coefficient of $x$ in the registered generating series is 1. The root specifies the exterior face and can move along it. [Model and admissibility](Tip.lean) · [Isomorphism and coefficient](TipIso.lean) · [Literal source statements](TipGuard.lean)

This is the side-one entry in Nico Van Cleemput's sequence. Brinkmann and Van Cleemput classified and generated patches of this kind, and the earlier enumeration gives the same value. The Lean proof constructs the isomorphism from the registered patch axioms without a bound on the number of interior hexagons. [Sequence](https://oeis.org/A197988) · [Brinkmann and Van Cleemput](https://doi.org/10.1016/j.dam.2011.06.014) · [Earlier enumeration](exact.md)

## Why the three spokes meet

The registration requires a pentagon on the rim. Take its cubic start as the origin and follow the outer face, numbering its darts $u_0,\ldots,u_8$. Their start vertices are cubic exactly at $u_0,u_3,u_6$ in either orientation of the degree word. Write $T$ for the turn permutation and $I$ for the edge flip. For $j$ modulo 3 put $p_j=T(u_{3j})$ and $q_j=I(p_j)$. Neither radial dart belongs to the exterior face. A degree-two vertex must touch that face, so the turn orbit of each $q_j$ has size three. [Boundary word](TipWord.lean) · [Radial darts](TipCore.lean)

Four face steps take $q_{j+1}$ to $p_j$. Closing this face thus gives $Tq_j=q_{j+1}$ for a pentagon and $TITq_j=q_{j+1}$ for a hexagon. The starting pentagon gives $Tq_0=q_1$. If the last face is a pentagon, $Tq_2=q_0$ and $T^3q_2=q_2$ give $Tq_1=q_2$. If the two remaining faces are both hexagons, their equations give $TITq_1=q_2$ and $TITq_2=q_0=T^2q_1$. The latter gives $Tq_2=ITq_1$, hence $T^2q_2=q_2$, impossible in a turn orbit of size three. Thus $Tq_j=q_{j+1}$ holds all the way around. The inner ends of the spokes are the three darts of a single vertex. [Radial cycle proof](TipCore.lean)

The nine outer darts, their nine flips, the three $p_j$ and the three $q_j$ define a map from the concrete 24-dart model into any admissible patch. Direct equations show it respects both turns and flips. Only the first model dart maps to $u_0$, and this singleton-fiber property propagates over the connected model. The image is itself closed under turns and flips, so connectivity of the given patch makes it surjective. The concrete model satisfies the registration's vertex-deletion connectivity clause using a spanning-tree certificate for each of its ten possible deleted vertices. [Dart isomorphism](TipIso.lean) · [Existence certificate](Tip.lean)

## Reproduction

With Lean 4.33.1 and the registered mathlib environment on `LEAN_PATH`, the twelve manifest entries include both original registration files and every local import. Run from the directory containing the sources.

```sh
sha256sum -c side-one.sha256
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
while read -r digest src; do
  lean -o "${src%.lean}.olean" "$src" || exit 1
  module=$(echo "${src%.lean}" | tr / .)
  leanchecker "$module" || exit 1
done < side-one.sha256
```
