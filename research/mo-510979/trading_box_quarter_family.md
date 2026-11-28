# Optimal box trading at every order congruent to one modulo four

**Theorem.** For each $n\equiv1\pmod4$, there is a schedule of exactly $\binom n2$ trades in which each of $n$ tokens visits all $n$ boxes. In particular this holds for every prime congruent to one modulo four. The [construction for orders five modulo eight](trading_box_prime_family.md) supplies half of the residue classes in this theorem. We prove the other half by reading one part of the same schedule backwards. [Original question](https://mathoverflow.net/questions/510979) · [Generator and replay](trading_box_prime_family.py)

Suppose $n=2m+1$ with $m\equiv0\pmod4$. Order 1 is immediate, order 9 is recorded by JetfiRex, and the earlier certificate settles order 17. Take $m\ge12$. The reflection and the trades involving the extra token or box in the linked construction require only the following two properties of the $B$-side schedule.

1. Token $j$ visits the complement of $\{j,j+1,j+2\}$, with the two additional visits at positions 1 and 2 when $j=0$.
2. If $G(j)$ is the starting position of token $j$, there exists a fixed-point-free involution $F$ for which $GF$ has a square root $W$. Then $C=WF$ gives $CFC=G$.

The twenty-to-twenty-one trade replacement and its signed arrival table are valid for every even $m\ge12$. Its twelve physical indices are distinct, its starting token labels are given by a permutation, and the five required rounds exist. In particular the table works at $m=12$ even though the residues cross the interval endpoints. Run this modified $B$-side schedule backwards, with each token starting at its former final position. Its visited sets are unchanged, proving property 1.

To find $G$ after reversal, before the replacement the former final position of token $j$ was $j-1$ if $j$ was even and $j+3$ if $j$ was odd. Replaying the same finite replacement from its listed starting tuple changes the former final positions only as follows, in signed coordinates modulo $m$.

| Token $j$ | −5 | −1 | 0 | 1 | 2 | 4 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $G(j)$ | 2 | 3 | −2 | 5 | −1 | 1 | 4 |

The resulting permutation has the 3-cycle $(0,m-2,m-3)$. The complementary cycle starts at 1, then 5, then traverses the pairs $(8,7),(10,9),\ldots,(m-4,m-5)$ in that order, then $2,m-1,3,6,4$, and returns to 1. This list also applies at $m=12$, when the paired segment has only $(8,7)$. The two cycle lengths are $3$ and $m-3$.

For each of these odd cycles $(v_0,\ldots,v_{2k})$, let $F$ exchange $v_1$ with $v_2$, $v_3$ with $v_4$, and so on, and pair the two unused starting vertices $v_0$ across the cycles. This is a fixed-point-free involution. In $GF$, every $v_{2i}$ with $i>0$ is fixed. The positive odd positions of each cycle form a path through $v_1,v_3,\ldots,v_{2k-1},v_0$, and $v_0$ then maps to the first odd position of the other cycle. The single nontrivial cycle of $GF$ therefore has length $m/2+1$, which is odd. A cycle of odd length $d$ has its $(d+1)/2$ power as a square root. This gives property 2.

Using $G$ in the joining step now places the twin tokens at the required starting positions. Reversal preserves the number of trades. The reflection argument gives the claimed $m(2m+1)=\binom n2$ trades. The remaining odd orders in the source question are $n\equiv3\pmod4$.

## Independent internal review

A reviewer traced the changed endpoint permutation directly from the terminal exchange list, then implemented the gluing with different representatives of the two odd cycles and different orders for the matching pairs. At $m=12$, where the local signed interval occupies the entire cycle, they found $G=(0,10,9)(1,5,8,7,2,11,3,6,4)$, in agreement with the formulas. They independently checked the half-word's orbit representatives and replayed 1,107,888 trades at 39 orders in this second class. Separate checks covered orders 1, 9 and 17. The generator includes the reviewer’s 36-trade witness for order 9 and reads the existing certificates for 13 and 17. The combined theorem passed internal review.
