# The (3,2) pebbling game on complete graphs

For every odd $n\ge7$ the least number of pebbles for which **all** assignments
on $K_n$ win for the next player is $2n+3$. For every even $n\ge6$ it is
$2n+9$. This answers the two conjectures of Barker, DeStefano, Fiorini, Gohn,
Miller, Roeder and Wong in [OEIS A346401](https://oeis.org/A346401).
The following computer-assisted proof also classifies *all* odd-total losing
positions for these vertex counts. We credit the predecessor analysis of
Fiorini, Lind, Woldar and Wong for the ordinary (2,1) game
([JIS, 2021](https://cs.uwaterloo.ca/journals/JIS/VOL24/Wong/wong31.html)).
Barker et al. studied generalized play on $K_3$
([JIS, 2024](https://cs.uwaterloo.ca/journals/JIS/VOL27/Wong/wong43.html)).
Here the move removes three pebbles from one vertex and adds two to another.

## Classification of odd totals

Encode an assignment by $(a,b,c;H)$, where $a,b,c$ are the multiplicities of
0, 1, 2 and $H$ is the sorted tuple of piles of size at least 3. The encoding
identifies permutations of vertices, which preserve the game. Call a position
P if it loses for the player about to move, and N if it wins. The following
table defines a predicate $F$ on odd-total positions with $n\ge6$. An omitted
entry is false. Each column gives the exact condition for $F$ to hold.

| $H$ | odd $n$ | even $n$ |
|---|---|---|
| empty | always | always |
| (3) | $a=0$ | $a=0$ |
| (3,4) | | $a=b=0$ |
| (4,4) | | $a=1$ |
| (4,5) | | $a=1$, $b\ge2$, $c\ge1$ |
| (5,5) | | $a=1$ or $(a=0,b=1)$ |
| (7) | $b=c=0$ | $b=c=0$ or $(a=1,b\ge2)$ |
| (8) | $c=0$ and $(a=1$ or $b=1)$ | $(c=0,b=1)$ or $a=c=0$ or $(a=1,b\ge1,c\ge1)$ or $(a=0,b=1)$ |
| (9) | $a=c=0$ | $(a=0,c=1)$ or $(a=1,b=0)$ or $a=b=0$ |

We verify for *every* position $s$ of odd total that
$$
 F(s)\quad\Longleftrightarrow\quad
 \text{for every move }s\to p\text{ there exists a move }p\to t
 \text{ with }F(t).                                                 \tag{1}
$$
Since every move lowers the total by one and a terminal position is P,
well-founded induction on the total then identifies $F$ with P.

**Truncation.** If one of $a,b,c$ is larger than 8, replace it by 7 or 8 of the
same parity. Repeat for all three, retaining every larger pile. The number
of vertices stays at least 6: if any clipping occurs the clipped position
retains at least seven vertices of that size. The parities of both the order
and the total stay fixed. All comparisons in the table distinguish only
0, 1 and counts at least 2. Thus clipping preserves the left side of (1).
It also preserves its right side. In fact we can match any path of at most
two moves in either direction, using the same ordered pair of pile sizes at
each step. For each clipped size the two multiplicities differ by the same
even constant along matched paths. Initially the smaller is at least 7, and
at every step it drops by at most two. Before each move the smaller is at
least 5, enough even for selecting two different equal-size piles. At the
end it is at least 3, so all comparisons in the table still agree. Other
multiplicities agree exactly. This gives matching first moves and matching
replies for *each* first move, as required by the quantifiers in (1).

**Exhaustive certificate.** It remains to verify (1) on positions with
$a,b,c\le8$. An endpoint $t$ of a two-move path from such a position has
low counts at most 12 (at most two gains per move). Generate every table
position $t$ with each low count at most 12, $n\ge6$ and odd total.
Generate all their one- and two-step predecessors. A predecessor is obtained
by selecting two distinct vertices with sizes $i,j$, requiring $j\ge2$,
and replacing the selected values by $i+3,j-2$. This is exactly the inverse
of a legal move. In the forward direction the replacements are $i-3,j+2$
with $i\ge3$. In both directions two equal sizes may be selected precisely
when their multiplicity is at least two.

Test (1) on all two-step predecessors with low counts at most 8 and all
table positions with those counts. Every omitted clipped position is
outside $F$, hence nonterminal since all terminal positions are listed.
It has a move, and has *no* two-step path ending in $F$ by construction;
thus (1) holds there too. The finite calculation below gives the sizes of
the sets (duplicates removed). The accompanying [Python 3 certificate](certificate.py)
generates the sets and checks (1) directly, without tabulating game outcomes
at any finite range of vertex counts.

| set | cardinality |
|---|---:|
| table endpoints with low counts at most 12 | 1326 |
| distinct one-step predecessors | 4202 |
| clipped candidates tested, including the table entries | 6909 |
| table entries among the candidates | 458 |
| candidates disagreeing with (1) | 0 |

## The least total

Write $B=2n+3$ for odd $n$ and $B=2n+9$ for even $n$. When $n$ is odd,
the single 3 over a background of 2s has total $2n+1$ and is P. It attains
the maximum odd P total: terminal positions have total at most $2n$,
the 3 row allows at most $2n+1$, and in the 7, 8, 9 rows the table bounds
the total by $7,n+7,n+8$ respectively. Here $n+8\le2n+1$ for $n\ge7$.
When $n$ is even, one 9 over a background of 2s is P and has total $2n+7$.
For every listed $H$ the sum of $h-2$ over $h\in H$ is at most 7, so
no odd P position has larger total. Therefore $B-2$ has a P witness and
every position at $B$ is N.

Every total through $2n$ has a terminal assignment (fill bins to at most 2).
Every assignment of total above $2n$ admits a move. If some $t>2n$ has
only N positions, then $t+1$ has only P positions and $t+2$ only N, and
this alternation continues. An odd such $t<B$ would make every position at
$B-2$ N. An even such $t<B$ would make every position at $B+1$ N, although
every position there is P because $B$ is all N. There is an assignment of
each total on $K_n$. This establishes the asserted least totals.
