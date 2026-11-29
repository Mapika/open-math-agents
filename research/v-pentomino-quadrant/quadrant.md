# The possible hole pairs for a V-pentomino packing of the quadrant

The quadrant of square cells with nonnegative row and column indices admits a packing by V-pentominoes covering every cell except $(0,0)$ and $(2,0)$. A second packing has holes at $(0,3)$ and $(3,2)$. Together with their transposes these realize every possible pair of holes for the infinite quadrant. The V has two arms of three cells with a common endpoint. This is the same shape used in Cibulis's square packing problem. A finite corner obstruction that applies regardless of what happens beyond the two open sides can therefore force at most two holes in one corner. Four copies of such a local estimate give at most eight forced holes. The quadrant construction alone gives no way of joining four corners in a finite square. [Cibulis's problem, OEIS A214294](https://oeis.org/A214294)

The bound is attained as a local obstruction. The independent [corner search](corner_bound.py) enumerates every possible placement meeting the first $9\times9$ cells, allowing tiles to cross its two outer edges. Every such packing leaves at least two cells uncovered there. If a $16\times16$ corner has just two holes, their coordinates must be one of the following pairs, up to interchange of row and column:
$$
\{(0,0),(2,0)\},\qquad \{(0,3),(3,2)\}.
$$
The recursion selects an uncovered cell and tries all tiles containing it or designates it a hole. It tracks the full cells of each selected tile, including cells beyond the test corner. For the larger test it excludes the four permitted pairs only after using the full hole budget. The two quadrant constructions realize both pairs and transposition gives the other two. For square boards of side $n\ge18$, four disjoint $9\times9$ corners give $a(n)\le\lfloor(n^2-8)/5\rfloor$.

## Construction

The [table and verifier](quadrant.py) specify a tile, or an empty entry, for each possible top-left anchor $(i,j)$ of a $3\times3$ bounding box. An entry A, B, C, D uses respectively the top-left, top-right, bottom-left or bottom-right corner. The tile consists of the row and column of that box through the indicated corner.

Give anchors with a negative coordinate an empty entry. For nonnegative coordinates repeat the replacement $(i,j)\mapsto(i-10,j-5)$ as long as $i\ge13$ and $j\ge6$. In the remaining pair, reduce every row index $i\ge16$ modulo six into $16,\ldots,21$, and every column index $j\ge9$ modulo six into $9,\ldots,14$. Read the resulting entry of the displayed table in the verifier. This defines a set of placements throughout the quadrant.

Let $M(r,c)$ count the selected tiles meeting a cell. Its nine possible anchors have coordinates $(r-i,c-j)$ with $0\le i,j\le2$. Each letter contributes one exactly when its row or column within that box contains the cell. Three reductions suffice.

* If $r\ge15$ and $c\ge8$, every candidate anchor undergoes the first simultaneous subtraction. Hence $M(r,c)=M(r-10,c-5)$.
* If $r\le14$ and $c\ge22$, each nonnegative candidate anchor has at most one simultaneous subtraction. The corresponding anchor six columns to its left takes the same number of steps: its column before subtraction is at least $22-2-6=14$. Its column afterwards is at least $14-5=9$. The two final columns agree modulo six, so $M(r,c)=M(r,c-6)$. Negative row anchors remain empty in both counts.
* If $c\le7$ and $r\ge34$, each candidate with nonnegative column has at most one simultaneous subtraction. The anchor six rows higher takes the same number of steps, with row at least $34-2-6=26$ before subtraction and at least $26-10=16$ afterwards. Thus $M(r,c)=M(r-6,c)$. Negative column anchors remain empty.

Outside $0\le r<34$, $0\le c<22$ at least one reduction applies and decreases $r+c$. None can reduce to either specified hole: the first lands in rows at least five, the second in columns at least sixteen and the third in rows at least twenty-eight. The verifier checks the 748 base multiplicities from the literal table. Both holes have multiplicity zero and every other base cell has multiplicity one. Induction gives these values throughout the quadrant, proving disjointness as well as coverage.

The six-cell periods along the axes are visible in earlier square packings by Rahid Zaman. The diagonal translation and the explicit extension of the two-hole corner are the construction used here. For finite squares, earlier exact values through $n=31$ are recorded with Alper Ferudun's computations. [Prior constructions and finite results](https://oeis.org/A214294)

## The other pair

The [second table](other_corner.py) uses the same four letters and counting convention. Starting at an anchor $(i,j)$, subtract $(5,5)$ while $i\ge18$ and $j\ge12$. Then reduce all $i\ge21$ into $21,\ldots,26$ and all $j\ge15$ into $15,\ldots,20$, modulo six in each coordinate.

The cell multiplicities now satisfy $M(r,c)=M(r-5,c-5)$ for $r\ge20$, $c\ge14$. When $r\le19$ and $c\ge28$, each nonnegative anchor and its translate six columns to the left take the same number of diagonal steps, at most one. The smaller final column is at least $28-2-6-5=15$, giving the horizontal recurrence. When $c\le13$ and $r\ge34$, the corresponding argument in the other direction leaves the smaller row at least $34-2-6-5=21$, giving the vertical recurrence. All three translations preserve the set of candidate orientations, including the empty entries for negative coordinates, and none lands on a prescribed hole. The script checks all 952 cells of the remaining $34\times28$ rectangle. Exactly $(0,3)$ and $(3,2)$ have zero multiplicity. The same induction proves the claimed second packing.
