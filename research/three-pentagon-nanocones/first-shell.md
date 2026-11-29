# First shell of a rotation-fixed three-pentagon nanocone

For every positive side parameter $n$, a canonical patch fixed by a one-side rotation has exactly $3n$ distinct faces touching the exterior. Three are pentagons and $3n-3$ are hexagons. Each has exactly one degree-three exterior dart whose opposite dart belongs to that face. Every edge with both vertices on the exterior has an exterior dart. These conclusions apply to each class with a fixed mark of either nontrivial boundary rotation, including $n=1$. [Physical theorem](FixedShell.lean) · [Literal fixed-marking statement](ShellGuard.lean)

A repeated first-shell face would force an interior edge between two exterior vertices. Suppose there is such an edge. The proof constructs a binary coloring of the actual faces whose interface is the edge together with a boundary arc. The equality of the edge cycle space and the face-interface space follows from the registered Euler identity and connectivity. This also rules out alternating chord endpoints, so one can take the arc shorter than one side. Exactly one pentagon start occurs in every interval of one full side. The shorter arc therefore selects at most one pentagon. [Cycle space](PlanarCut.lean) · [Short chords](ShortChord.lean) · [Pentagon bound](EarPentagons.lean)

For a set of selected faces, call the number of its darts at a vertex the level of the vertex. Let $b_1,b_2$ count vertices of levels one and two. The exact incidence identity is $p+b_1-b_2=6(V-E+F)$, where $p$ is the number of selected pentagons. For the chord and shorter arc the two endpoints have level one, and between them the number of degree-two vertices exceeds the number of degree-three vertices by one or two. Consequently $b_1-b_2$ is three or four. The incidence identity forces $p\ge2$, giving the contradiction. [Curvature](Curvature.lean) · [Boundary word](ShortArc.lean) · [Vertex counts](EarCounts.lean)

The motivating classification and generator are due to Brinkmann and Van Cleemput. The first-shell count appears in the earlier rotation enumeration. The Lean theorem verifies this geometric step for the finite permutation definitions. Determining whether two patches with the same rim phase have isomorphic flat fillings is a further step toward the rotation count. The geometric three-ear argument gives another proof of the chord exclusion. [Brinkmann–Van Cleemput](https://doi.org/10.1016/j.dam.2011.06.014) · [Earlier enumeration](exact.md) · [Three-ear proof](ears.md) · [A197988 reduction](https://github.com/lefttosolve2/open-math-agents/pull/116139)

## Reproduction

Use Lean 4.33.1 and the mathlib revision of the registered formal conjectures environment. From this directory, with that environment's library directories in `LEAN_PATH`, compile the 26 manifest entries in the given dependency order and replay the kernels. The two `OMAStatements` sources are the original registrations.

```sh
sha256sum -c first-shell.sha256
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
while read -r digest src; do
  lean -o "${src%.lean}.olean" "$src" || exit 1
  module=$(echo "${src%.lean}" | tr / .)
  leanchecker "$module" || exit 1
done < first-shell.sha256
```

The complete source closure and both theorem interfaces passed kernel replay. The fixed-coset guard prints only `propext`, `Classical.choice`, and `Quot.sound`.
