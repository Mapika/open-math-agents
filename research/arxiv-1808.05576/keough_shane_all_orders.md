# A sharp bound for the number of dominating sets in a graph and its complement

Let $D(G)$ denote the number of dominating vertex subsets of a finite simple graph. For $n=|V(G)|$, put $a=\lfloor n/2\rfloor$ and $b=n-a$. We prove
$$
D(G)+D(\overline G)\le 2(2^a-1)(2^b-1)+2.
$$
The balanced complete bipartite graph attains the bound. This is Conjecture 1.2 of Lauren Keough and David Shane. Their paper verifies all graphs through order ten. Sanh proves the bipartite case. A public November 19 proof gives the bound and classifies equality for $n\ge160$. The argument here uses at most six vertices of an induced subgraph to control all orders. [Keough and Shane](https://arxiv.org/abs/1808.05576) · [Sanh](https://arxiv.org/abs/2607.25188) · [Previous large-order proof](https://github.com/mxym/math/pull/137)

## Splitting at a disconnected graph

Write $M_j=2^j-1$. Suppose $G$ is the disjoint union of nonempty induced subgraphs on $p,q$ vertices, denoted $P,Q$. In $G$ a dominating set must dominate both parts. In the complement every subset meeting both parts dominates. Therefore
$$
D(G)+D(\overline G)=D(P)D(Q)+M_pM_q+D(\overline P)+D(\overline Q).
$$
If both parts are complete the right side is $2M_pM_q+2\le2M_aM_b+2$ by integer balancing. If both are noncomplete, $D(P)\le M_p-1$, $D(Q)\le M_q-1$, and $D(\overline P)+D(\overline Q)\le M_p+M_q$. This gives at most $2M_pM_q+1$.

If only $Q$ is noncomplete, two nonadjacent vertices give two distinct singletons that fail to dominate it. Thus $D(Q)\le M_q-2$ and $D(\overline P)=1$. The desired comparison follows from
$$
2^q+4\,2^p\ge 2(2^a+2^b).
$$
Indeed $q$ and $p+2$ have sum $n+2$, so the minimum of $2^q+2^{p+2}$ at fixed sum occurs at $a+1,b+1$. This also proves the result when $\overline G$ is disconnected, by symmetry. [Two-part counting details](keough_shane_disconnected.md)

## Counting by a restriction to five or six vertices

Color edges of $G$ red and edges of $\overline G$ blue, and let $N_c(i)$ be the open neighborhood of vertex $i$ in color $c$. The number of failures of domination counted across the two graphs is
$$
F=2^{n+1}-D(G)-D(\overline G)
  =\sum_{c\in\{R,B\}}\left|\bigcup_i 2^{N_c(i)}\right|.
$$
Failure to dominate $G$ is witnessed by some vertex outside the set whose incident edges to the set are all blue. The target is $F\ge 2(2^a+2^b)-4$.

For any nonempty vertex set $H$ and any trace $T\subseteq H$, restrict the witnesses to $i\in H$ such that $T\subseteq N_c(i)\cap H$. Each such $i$ certifies exactly $2^{d_c(i)-d_c^H(i)}$ subsets with trace $T$, by free choice of neighbors outside $H$. Their union contains at least the largest of these families, and different traces are disjoint. Consequently
$$
 F\ge \sum_c\sum_{T\subseteq H}
       \max_{\substack{i\in H\\T\subseteq N_c(i)\cap H}}
             2^{d_c(i)-d_c^H(i)},\qquad \max\varnothing=0. \tag{1}
$$

Let $n=2k+e$ with $e\in\{0,1\}$, and write $z_i=d_R(i)-k$. A single neighborhood suffices if any vertex has $z_i\notin\{-2,\ldots,1+e\}$. For even $n$ one of its two degrees is then at least $k+2$; for odd $n$ one is at least $k+3$. The single neighborhood contributes at least $4\cdot2^k$ or $8\cdot2^k$ respectively. Hence all further cases lie in the stated degree window.

Suppose $n\ge6$ and both colors are connected. By Seinsche's characterization there is an induced path with successive vertices $0,1,2,3$. Choose a fifth vertex arbitrarily at even order. At odd order, if some vertex has nonzero $z_i$, choose it as the fifth vertex when the path itself contains no such vertex. Otherwise choose any fifth vertex. At odd order, this selection includes a vertex of nonzero offset whenever one exists in the graph. [Seinsche, 1974](https://www.sciencedirect.com/science/article/pii/009589567490063X)

Normalize (1) by multiplying by $128/2^k$. The red and blue weights for each eligible witness are then the integers $2^{7+z_i-d_R^H(i)}$ and $2^{7+e-1-z_i-d_B^H(i)}$. All exponents are nonnegative. A five-vertex extension of the fixed path has just sixteen patterns, specified by the binary mask of red edges from the fifth vertex to vertices $0,1,2,3$, with vertex zero in the low bit. The table gives the minima of this normalized lower bound over the four choices per offset at even order and the five choices per offset at odd order, omitting the all-zero vector at odd order.

| Fifth vertex mask | Even | Odd | Fifth vertex mask | Even | Odd |
|---:|---:|---:|---:|---:|---:|
|0|552|784|8|528|768|
|1|528|768|9|528|816|
|2|560|784|10|528|768|
|3|528|768|11|528|768|
|4|560|784|12|528|768|
|5|528|768|13|528|768|
|6|592|816|14|560|784|
|7|560|784|15|552|784|

At odd order, if every $z_i=0$, append two vertices to the path. The fifth and sixth vertices have $16$ and $32$ possible adjacency masks, respectively. In (1) the two weights are just $2^{7-d_R^H(i)}$ and $2^{7-d_B^H(i)}$. The minimum over all 512 patterns is **812**.

All entries come from summing integer maxima over the $32$ or $64$ traces, testing every admissible degree vector. The [standalone Python certificate](keough_shane_five.py) specifies the complete computation. Since $4\cdot128=512$ and $6\cdot128=768$, the results imply $F\ge4\cdot2^k$ at even order and $F\ge6\cdot2^k$ at odd order. Each exceeds the required bound by at least four. The disconnected argument covers the remaining graphs of order at least six. At orders zero and one each graph has exactly one dominating set, so the sum is two. Orders two through five are included in Keough and Shane’s published finite verification. Thus the bound holds for all orders.

## Which graphs attain the maximum

For $n\ge4$, equality holds exactly for the balanced complete bipartite graph and its complement, up to isomorphism. Indeed, for $n\ge6$ the trace argument gives a strict inequality whenever both colors are connected. At $n=4$ the only such graph is the path on four vertices, by Seinsche. Each color has exactly seven failed subsets, whereas the conjectured extremum would require twelve failures in total. At $n=5$ the five-vertex table still proves strictness if some degree differs from two. A connected graph in which every degree is two is then the five-cycle. Each color of the cycle has eleven failures, consisting of the empty set, five singletons, and five pairs. Equality would require twenty failures in total.

Consider the disconnected color. Both parts noncomplete gave strict inequality. If exactly $Q$ is noncomplete, equality would require $D(\overline Q)=M_q$ and $D(Q)=M_q-2$. The first condition makes every singleton dominating in $\overline Q$, so $Q$ is edgeless. Then $D(Q)=1$, forcing $q=2$. Equality in integer balancing also requires $q$ and $p+2$ to differ by at most one. This forces $p=1$, excluded here. Thus the two parts must be complete and of balanced sizes. Conversely their disjoint union and its complement attain the bound by the composition identity. At orders zero through three every graph attains the bound, as direct enumeration gives total domination counts $2,2,4,8$, respectively.
