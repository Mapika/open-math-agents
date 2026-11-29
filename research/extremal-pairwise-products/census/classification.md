# The first universal integer maximum for eight-point product orders is 371

Take the strict order of all 36 pair products, including squares, of eight decreasing positive reals. Schoenfield's prescribed maximum 307 realizes **7,325,640 of the 7,325,650** possible orders by tuples of decreasing positive integers. The ten exceptions have least possible largest entries **318, 318, 319, 319, 323, 332, 335, 343, 352 and 371**. Requiring *all* orders to occur with the *same* exact largest entry, the smallest such entry is **371**. We prove occurrence at 307 and 371 separately; the fixed-maximum counts need not be monotone. [Schoenfield, A259762](https://oeis.org/A259762) · [Schoenfield’s fixed-top convention and examples](https://oeis.org/A237749) · [the seven-point result](https://github.com/Mapika/open-math-agents/blob/4902b458d11546a17e142922e1b46bbba6f8489c/research/extremal-pairwise-products/seven.md).

**Total number of types.** Taking logarithms replaces products by pair sums of eight strictly ordered marks. Comparisons not forced by the order of the marks have the outer and inner form $i<p\le q<j$: comparing $y_i+y_j$ with $y_p+y_q$ compares the disjoint distances $y_p-y_i$ and $y_j-y_q$. Similarly the comparison of two overlapping distances reduces to equality or comparison of their disjoint outside pieces (and nested distances have forced ordering). Thus strict pair-product types are equivalent to the orders of the sums of consecutive subsets of the seven positive gaps between successive marks. Laaksonen gives 7,325,650 orders for seven gaps, counting reflections distinctly. The seven-mark prefix count of 107,498 also appears directly in the additive 2-multiset enumeration of Conder, Marshall and Slinko. [Laaksonen, Counting Orderings of Sums](https://www.cs.helsinki.fi/u/ahslaaks/orderings.html) · [Conder, Marshall and Slinko, §4.5](https://www.math.auckland.ac.nz/~conder/preprints/multisetorderings.pdf).

**Positive certificates.** A record gives the six integer coordinates following a prescribed top $M$, in decreasing order. The first seven entries determine the order of their 28 products. Append each positive integer $z$ smaller than the seventh entry and discard ties. The product $z^2$ is smallest, the other seven new products have known relative order, and the insertion positions of those seven products among the 28 old ones uniquely determine the full order. Grouping records by their old order and deduplicating these seven-position codes within each group gives:

| Exact top | Seven-entry prefixes provided | Groups | Distinct strict eight-point orders |
|---:|---:|---:|---:|
| 307 | 955754 | 107498 | 7325640 |
| 371 | 905130 | 107498 | 7325650 |

Every counted order therefore has a witness with the *specified* top. Search tactics used to find the prefixes play no role in verifying the counts. The total real count proves that the second certificate is exhaustive.

**Ten exceptions.** Each line of `exceptional-orders.txt` gives a minimum maximum, eight ascending integer marks $d_i$ starting at zero, and an explicit decreasing integer witness $x$ achieving the minimum. A product order is encoded by the descending order of the pair sums $d_i+d_j$ (equivalently, the ascending order of the products $2^{-d_i}2^{-d_j}$). The checker forms all 36 sums and products, checks strictness, equality of both orders and pairwise distinctness of the ten types.

To certify each minimum $H$, search tuples whose coordinates lie in $[1,H-1]$. Fix the bottom coordinate, then tighten all eight integer intervals by strict decrease and by each required inequality $x_a x_b<x_c x_d$. If $L_i\le x_i\le U_i$, a necessary upper bound is $x_a\le\lfloor(U_cU_d-1)/L_b\rfloor$. Interchanging $a,b$ gives the other bound. Likewise $x_c\ge 1+\lfloor L_aL_b/U_d\rfloor$, and interchange $c,d$. For a square use the exact integer square root of the corresponding bound, rounding a strict lower bound upwards. Empty intervals terminate that branch. Once the bounds stop changing, exhaust every integer value of one unfixed coordinate and recurse. This covers every candidate since each tightening is necessary and each branch fixes an unassigned coordinate. All ten searches give empty solution sets below their respective witnesses.

This also proves the upper bound of 7,325,640 on the number of types possible at 307: the positive certificate attains that count, and the ten excluded types exhaust the difference from the real-type total. The final exceptional type cannot occur at any maximum below 371, giving the sharp common-maximum lower bound.

**Verification.** The Python checker uses arbitrary-precision integers. The positive checker uses C++17 and accepts tops at most 1000, so all coordinate products are at most one million. Each insertion position is between 0 and 28 and the seven 5-bit positions fit in a 64-bit unsigned integer. The positive files contain 107498 groups. Each group starts with its number of records as an unsigned little-endian 16-bit integer followed by six more such integers for each record.

```sh
python3 check_exceptions.py
c++ -O2 -std=c++17 check_positive.cpp -o check_positive
xz -dc top307.xz | ./check_positive 307
xz -dc top371.xz | ./check_positive 371
```
