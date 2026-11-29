# Exact V-pentomino packing numbers for sides 32 through 36

These are the maximum numbers of nonoverlapping V-pentominoes on unrestricted square boards.

| Side | Maximum | Zaman’s proposed value |
|---:|---:|---:|
| 32 | 202 | 202 |
| 33 | **214** | 215 |
| 34 | 228 | 228 |
| 35 | 242 | 242 |
| 36 | 256 | 256 |

Earlier values through 31 and Rahid Zaman’s conjecture for the subsequent terms are reported in [A214294](https://oeis.org/A214294). The [placements](packings.json) and [direct checker](witness.py) give matching constructions at 32, 34, 35 and 36. Each placement lists the top-left bounding-box coordinate and two bits selecting the corner of its V. At side 35 the 242 pieces cover 1,210 distinct cells and leave 15 holes. The [Lean proof](ThirtyFive.lean) checks this witness against the registered packing definition.

The calculation below excludes 203, 216, 229, 243 and 257 tiles respectively. Side 33 requires one further exclusion. The [illustrated counterexample and seven-case proof](../counterexample/counterexample.md) give a 214-tile packing and rule out 215. This establishes the exact value at every side in the table.

## Reduction of the upper bound

Let \(A=\lfloor(n^2-12)/5\rfloor\). A packing of at least \(A+1\) tiles leaves at most \(b=n^2-5(A+1)\) holes. Here \(b\in\{9,10,11\}\). For \(n\ge32\) the four corner regions of size \(16\times16\) are disjoint. At least one of them has at most two holes. By the [quadrant obstruction](../quadrant.md), that corner has exactly two holes in one of four configurations, even when placements cross its free edges. Reflect the board to move that corner to the northwest, then transpose if necessary. Its holes are either \(\{(0,0),(2,0)\}\) or \(\{(0,3),(3,2)\}\). These normalizations account for every putative larger packing, including packings with no symmetry.

The [CNF generator](exclude.py) includes all four orientations at all bounding-box positions. For each cell it requires exactly one covering tile or an optional hole. In the chosen corner it fixes precisely the prescribed holes. In each of the other three corner regions let the hole count be \(h_i\), necessarily at least two by the 9-square obstruction. A unary counter emits a flag whenever a threshold has been crossed. The global spare budget \(b-8\) applies to the holes outside these four regions together with the threshold flags for the third and subsequent holes in each other corner. It suffices to retain \(b-8+1\) flags beyond two in each corner, since any larger count already violates the budget. The one-direction counter clauses permit setting each flag equal to its true threshold, so any purported packing with at most \(b\) holes would satisfy the formula.

For each side from 32 through 36 and each of the two patterns, the generated CNF is unsatisfiable. The ten LRAT proofs were checked by deriving the empty clause with an independent checker. The [manifest](manifest.json) gives exact SHA-256 digests for each CNF and reference LRAT. The compact [replay script](replay.py) generates and checks the traces, one at a time, using Python's standard library, [CaDiCaL 2.1.2](https://github.com/arminbiere/cadical/tree/3ff42f04384489916f017acd6d5e7cbfa7257be7) and [Heule’s LRAT checker](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c).

```sh
python3 witness.py
python3 replay.py --solver cadical --checker lrat-check
```
