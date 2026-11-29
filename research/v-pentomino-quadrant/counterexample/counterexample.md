# The maximum on the 33 × 33 board is 214 V-pentominoes

Rahid Zaman proposed that the maximum number of disjoint V-pentominoes on an \(n\times n\) square is \(\lfloor(n^2-12)/5\rfloor\) for every \(n\ge17\). The formula gives **215 at side 33**. We prove that the maximum is **214**. Cibulis posed the packing problem. Zaman and Alper Ferudun contributed the reported finite results through side 31. The shape consists of a row and a column of a three-square meeting at one of its corners. [OEIS A214294](https://oeis.org/A214294) · [Registered conjecture](https://github.com/lefttosolve2/open-math-agents/pull/64871)

## Lower bound

The [explicit list](packing33.json) gives 214 placements. A list entry \((r,c,a,b)\) gives the center of a three-square and two signs. Use the three cells in row \(r+a\) and the three cells in column \(c+b\) of this three-square. Their intersection is the corner cell. The 214 sets occupy 1,070 distinct cells of \(\{0,\ldots,32\}^2\), leaving 19 holes. The replay script checks each placement against the unoccupied board. [Verifier](replay33.py)

![A 33 by 33 board packed with 214 V-pentominoes. The 19 uncovered cells are dark red.](packing33.png)

## Upper bound

A packing of more than 215 tiles contains a subset of 215 tiles. It therefore suffices to exclude a packing of exactly 215. Such a packing would leave \(33^2-5\cdot215=14\) holes. Take the four disjoint \(16\times16\) corner squares. The remaining cells form the middle row and column. Each corner has at least two holes. When exactly two occur, their coordinates relative to the corner are one of the following four pairs:
\[
\{(0,0),(0,2)\},\quad \{(0,0),(2,0)\},\quad
\{(0,3),(3,2)\},\quad \{(3,0),(2,3)\}.
\]
The corner lemma allows tiles to cross both inside edges of the corner square and keeps track of their full five-cell footprints. Its short exhaustive verifier is included in the earlier [proof of the corner lemma](../quadrant.md) and can be run directly with [corner_bound.py](../corner_bound.py).

If any corner has two holes, reflect the entire board to put it in the northwest. Transpose the whole board when necessary. This leaves two cases, with northwest holes \(\{(0,0),(2,0)\}\) or \(\{(0,3),(3,2)\}\). The other three corners each contribute at least two holes. Their combined excess over two, plus the number of holes on the middle cross, is six.

If all corners have at least three holes, only two holes remain to distribute after the first three in each corner. The exhaustive list of caps below is in northwest, northeast, southwest, southeast, middle-cross order. When two different corners receive one additional hole each, the two positions can be adjacent or opposite. Reflections and rotations only rename corners of the entire packing.

| Case | Four corner budgets | Middle-cross budget |
|---|---|---:|
| 2 | 3, 3, 3, 3 | 2 |
| 3 | 3, 3, 3, 4 | 1 |
| 4 | 3, 3, 3, 5 | 0 |
| 5 | 3, 3, 4, 4 | 0 |
| 6 | 3, 4, 4, 3 | 0 |

For each of these seven cases we introduce one Boolean variable for each of the \(4\cdot31^2=3,844\) placements. At every cell we require exactly one covering placement or the cell's hole variable. In the first two cases the two specified cells of the northwest corner forbid all incident placements, and the other 254 cells there require a covering placement. Each of the other three corners has a unary counting circuit. Its flags starting at the third hole are pooled with the hole variables of the middle cross. A cardinality bound of six imposes the excess budget. The circuit retains thresholds through nine holes per corner: a corner with nine holes already contributes seven excess flags. In cases 2 through 6 there is a separate upper bound on each of the five regions as in the table.

A geometric packing satisfying the case would give a satisfying assignment by selecting its tiles, setting exactly its holes true, and setting the counter variables to their actual thresholds. Each of the seven formulas instead admits an LRAT derivation of the empty clause. This excludes 215 tiles on the unrestricted board. Together with the exhibited 214-tile packing, it proves the claim.

## Reproduce the proof

The [generator](cert33.py) uses Python 3.11 or newer and python-sat 1.9.dev25. The [manifest](manifest33.json) records the exact DIMACS and LRAT digests and byte sizes. Install python-sat with `python3 -m pip install python-sat==1.9.dev25`, then run

```sh
python3 ../corner_bound.py
python3 replay33.py --solver /path/to/cadical --checker /path/to/lrat-check
```

The reference run used [CaDiCaL 2.1.2](https://github.com/arminbiere/cadical/tree/rel-2.1.2) and [Heule's lrat-check](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c). The second command regenerates and checks each case independently. To reproduce one case, append its number from 0 through 6. Temporary files are removed after each case. The independent LRAT checker must derive the empty clause in every case. A different solver version may generate a different proof. The script reports whether its hash matches the reference and verifies the generated derivation either way.

The [independent CNF audit](audit33.py) uses only the Python standard library. It reconstructs placements from signed arms and checks every geometric clause and the counting implications directly. To run it on retained DIMACS inputs called `case-0.cnf` through `case-6.cnf`, use `python3 audit33.py DIRECTORY packing33.json`.

The [Lean module](ThirtyThree.lean) checks the 214-tile witness against the registered source and deduces the exact maximum and failure of the conjecture from the single assertion that there is no packing of exactly 215 tiles at 33. The seven LRAT checks supply that assertion outside Lean.
