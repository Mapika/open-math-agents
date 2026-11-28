# Optimal box trading at every order congruent to five modulo eight

**Theorem.** If $n\equiv5\pmod8$, a sequence of exactly $\binom n2$ transpositions makes every one of $n$ tokens visit every one of $n$ boxes. This gives infinitely many prime orders by Dirichlet's theorem. Each transposition creates at most two new incidences, so the length is minimal.

JetfiRex asked for every odd order at least five and reported the positive cases 5, 7 and 9, the even-order construction and multiplicative closure. Alexander H published an explicit five-box schedule. Our earlier finite certificates include order 13. The argument below constructs every remaining order of this residue class, starting at 21. [Original question](https://mathoverflow.net/questions/510979) · [Cross-post](https://math.stackexchange.com/questions/5134286) · [Earlier certificates](https://github.com/Mapika/open-math-agents/blob/bc395f80f709295139dc3abc1b1238d44c756bba/research/mo-510979/README.md) · [Construction and replay](trading_box_prime_family.py)

## Reflection

Write $n=2m+1$, with $m\equiv2\pmod4$. Name the boxes and corresponding initial tokens $A_i,B_i$ for $i\in\mathbb Z/m$, together with one extra box and token $H$. Let $s$ exchange $A_i$ and $B_i$ and fix $H$.

We construct a word $U$ of trades from the identity configuration. Its visited incidences include every diagonal and precisely one representative of each two-element $s$-orbit of off-diagonal incidences, where $s$ acts on both token and box. Starting at the endpoint of $U$, run $U$ backwards to the identity, then run its reflected word $sU$. Every incidence occurs. Renaming tokens at the initial configuration gives the required identity start. We count the trades below.

## Joining two groups

Set $g(j)=j+3$ for even $j$ and $g(j)=j-1$ for odd $j$. This is an $m$-cycle because it exchanges the parity classes and its square adds two. We need permutations $C,F$ with $F$ a fixed-point-free involution and $CFC=g$ (composition acts right to left).

Write the cycle as $h_i=g^i(0)$. Set $F(h_i)=h_{1-i}$. Then $gF(h_i)=h_{2-i}$ has two fixed points and $(m-2)/2$ transpositions, an even number. It has a square root $W$ obtained by replacing each pair $(a,b),(c,d)$ of transpositions by $(a,c,b,d)$ and preserving its fixed points. Taking $C=WF$ gives $CFC=g$.

First cover all $A$-token/$A$-box incidences in $m(m-1)/2$ trades and end with token $A_i$ at $A_{F(i)}$. For this, list the pairs of $F$ consecutively around an even cycle, starting each pair at an even position. Alternate adjacent perfect matchings for $m-1$ rounds, moving tokens from even starting positions backwards and tokens from odd starting positions forwards. Everyone visits the entire cycle and ends with their partner.

Now exchange $A_x$ with $B_{C(x)}$ for every $x$. Token $B_{C(x)}$ is at $A_x$ and its twin $A_{C(x)}$ is at $B_{CFC(x)}=B_{g(x)}$.

## Trades on the A side

Exchange $H$ successively with $A_1,A_2,\ldots,A_{m-1},A_0$. The extra token now lies at $A_1$. Walk it through $A_0,A_{m-1},\ldots,A_2$. The extra box has seen all $B$-tokens, and the extra token has seen all $A$-boxes.

For $x\ne0$, token $B_{C(x)}$ visits precisely the $A$-indices $x,x+1,x+2$. It starts at $x$, passes through the extra box to $x+1$, and the extra token displaces it to $x+2$. Token $B_{C(0)}$ visits only $A_0$ on the $A$ side before ending in the extra box. Thus its twin on the $B$ side must visit every index except 0. For each other $x$, its twin must visit the complement of $\{x,x+1,x+2\}$.

## Trades on the B side

Refer to the token initially at $B_{g(j)}$ in this stage by its index $j$. On the standard even cycle of $B$-indices, run $m-4$ alternating adjacent perfect matchings. At round $r=0,\ldots,m-5$ exchange $x$ and $x+1$ for all $x\equiv1+r\pmod2$. Even-indexed tokens move forwards and odd-indexed tokens backwards. Every token $j$ visits exactly the complement of $\{j,j+1,j+2\}$. Its final position is $j-1$ for even $j$ and $j+3$ for odd $j$.

We modify the last five rounds so token 0 also visits 1 and 2. First assume $m\ge14$. In each of those rounds set aside the listed edges, specified by the left endpoint of $(x,x+1)$ in cyclic coordinates.

| Round from the end | Left endpoints |
|---|---|
| Fifth | 0, 2 |
| Fourth | 1, 3, −1 |
| Third | 0, 2, 4, −2 |
| Second | 1, 3, 5, −3, −1 |
| Last | 0, 2, 4, 6, −4, −2 |

The supports of the lists are the successive intervals $[0,3],[-1,4],[-2,5],[-3,6],[-4,7]$. Each next list contains every edge in its round touching the preceding interval. Thus the twenty selected transpositions can be moved to the end, in their given order, by commuting disjoint trades. Write $V$ for this terminal list.

Replace $V$ by the following 21 transpositions, read left to right and then top to bottom.

```text
(0,1) (0,-2) (2,5) (2,4) (1,2) (1,3) (0,1)
(0,-1) (0,3) (2,3) (3,5) (3,4) (4,6) (4,5)
(6,7) (-2,-1) (-3,-1) (1,-1) (1,2) (2,-2) (-4,-3)
```

The following finite verification uses integer labels before reducing them modulo $m$. At the end of the original rounds, box $x$ holds $x-3$ at an even index and $x+1$ at an odd index. Undoing $V$, the labels at indices $-4,\ldots,7$ immediately before the replacement are
`-2, 0, 2, 4, 6, -7, 8, -5, -3, -1, 1, 3`.
The arrival multisets for the old list and the replacement agree except for two extra arrivals of token 0. Each original arrival is tabulated here by token, and every entry has multiplicity one.

| Token | Old arrival positions | Extra arrival positions |
|---:|---|---|
| −7 | −4, −3, −2, −1, 0 | |
| −5 | −2, −1, 0, 1, 2 | |
| −3 | 0, 1, 2, 3 | |
| −2 | −3 | |
| −1 | 2, 3, 4 | |
| 0 | −2, −1 | 1, 2 |
| 1 | 4, 5 | |
| 2 | −1, 0, 1 | |
| 3 | 6 | |
| 4 | 0, 1, 2, 3 | |
| 6 | 1, 2, 3, 4, 5 | |
| 8 | 3, 4, 5, 6, 7 | |

The twelve physical indices are distinct modulo $m$. The terminal labels come from a permutation of all $m$ boxes, so they too are distinct after reduction. The table therefore applies at every required $m\ge14$. The extra arrivals are precisely the two missing from token 0.

For $m=10$, use the same table of left endpoints modulo 10, taking each edge only once per round. The last round has five selected edges instead of six. The replacement is the first fourteen trades in the displayed 21-trade list followed by
`(8,9) (7,9) (1,9) (1,2) (2,8) (6,7)`.
This finite case is reproduced by running `python3 search/Misc/trading_box_prime_family.py 21`. Direct replay gives 210 trades and 441 distinct incidences.

## Completion

Within a group, the half-word covers all $A$-to-$A$ incidences, while the $B$ group starts with all its diagonals. For each twin pair $B_{C(j)}, A_{C(j)}$, the first token's visited $A$-indices and the second token's visited $B$-indices are complementary. The extra token visits all $A$-boxes and the extra box receives all $B$-tokens. This supplies exactly one representative of each off-diagonal orbit.

The half-word uses $m(m-1)/2$ trades within $A$, then $m$ between groups, $2m-1$ involving the extra box or token, and $m(m-4)/2+1$ in $B$. Doubling gives $m(2m+1)=\binom n2$, as required.

## Independent internal review

A reviewer reimplemented the construction using different square roots of $gF$, a different order of the matching pairs and reversed orders within rounds. They verified the orbit condition and full coverage over 1,082,078 trades. Their strongest objection concerned the terminal replacement: moving a trade past a dependent trade could change intermediate incidences, even if the final permutation agreed. The nested support intervals permit only disjoint commutations, and the arrival table permits the endpoint permutation to change because the replacement ends the half-word. They checked $m=14$ and the exceptional $m=10$ separately. The theorem passed internal review.
