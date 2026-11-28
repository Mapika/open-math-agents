# How many proper edge colourings extend a prescription?

Yuhang Bai asks for a lower bound on the ratio of the number of proper
edge colourings of a finite simple graph to the number extending prescribed
colours on some of its edges. Write $m$ for the number of edges, $k$
for the number of labelled colours, and $s$ for the number of prescribed
edges. Assume the prescription has a proper extension. Write $N$ for the
total number of proper colourings and $N_p$ for the number of extensions.
[Bai's question, 3 June 2024](https://mathoverflow.net/questions/472523)

**Theorem.** If $k\ge 6m/7$, then
$$
          N/N_p\ \ge\ (2k/9)^s.
$$
Without a lower bound on the palette size relative to the graph, there is
no absolute $c>0$ for which $N/N_p\ge(ck)^s$, even if one restricts
to connected simple bipartite graphs with arbitrarily many edges and to $s=2$.

## A star and its remaining edges

The empty graph gives $N=N_p=1$. Assume $m>0$, take a vertex $v$
of maximum degree $D$, and denote its incident edges by $A$.
Each edge $e=xy$ outside $A$ has at most $2D-2$ adjacent edges.
It also has at most $m-D-1$ neighbours outside $A$ and at most two
inside $A$, one from each of $x,y$ to $v$. Simplicity is used here.
The smaller of $2D-2$ and $m-D+1$ is bounded by their weighted average
with weights $1/3,2/3$, which equals $2m/3$.

Start with the $s$ prescribed colours. Remove the prescriptions on edges
outside $A$ one at a time. Suppose the next edge is $e$. Group all
proper colourings satisfying the other prescriptions by their restriction
to the edges different from $e$. Every group that contains a colouring
with the prescribed colour at $e$ admits at least $k-2m/3$ choices at
$e$. Exactly one of these choices retains its prescribed colour. Thus
removing that prescription multiplies the number of extensions by at least
$k-2m/3$. In the proposed regime this factor is at least $2k/9$.

Let $r$ be the number of prescriptions left on $A$. Those $r$ colours
are distinct because the prescription extends. Permuting the palette acts
transitively on ordered choices of $r$ distinct colours and bijectively on
proper colourings. Removing these last prescriptions therefore multiplies
the count by the falling factorial $(k)_r$. For $1\le r\le k$,
$$
  ((k)_r)^{1/r}\ge (k!)^{1/k}\ge k/\mathrm e>2k/9 .
$$
The first inequality uses the $r$ largest entries in $1,\ldots,k$.
For the second, sum the logarithms over the full set and use
$\sum_{j=1}^k \log j\ge\int_1^k\log x\,dx=k\log k-k+1$.
For $r=0$ the factor is one. Multiplication yields the stated bound.

## Two prescribed edges can force each other's colour

For every integer $k\ge2$, take two disjoint copies of $K_{k,k}$,
with chosen edges $x_1y_1,x_2y_2$, where the $x$'s are on the left.
Delete the chosen edges and insert $x_1y_2,x_2y_1$. The graph is simple,
connected, bipartite and $k$-regular, with $m=2k^2$ edges.
A proper $k$-colouring exists. Label the two shores in each block modulo
$k$, give an edge from $i$ to $j$ colour $j-i$, and take the
deleted edges to have both labels zero. Give the two inserted edges colour
zero.

In any proper $k$-colouring each colour class is a perfect matching.
The first block has $2k$ vertices. For each colour, the matching covers
twice the number of its internal edges plus the number of its crossing
edges in this block. Its number of crossing edges is therefore even.
There are just two crossing edges, so the colour class containing either
one contains both. Prescribe colour zero on both. Palette symmetry implies
that exactly $N/k$ proper colourings extend this prescription. Thus
$N/N_p=k$ for $s=2$. Taking $k>c^{-2}$ violates the proposed unrestricted
bound and allows $m$ to grow without limit.

[Exact finite checks](bai_edge_colour_extensions.py)

The parity argument is the even-order case of the standard edge-colouring
Parity Lemma. Its application here forces the two prescribed colours to agree.
[Zatesko et al., §2, p. 2060](https://doi.org/10.1051/ro/2024068)
