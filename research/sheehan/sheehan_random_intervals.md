# How often does a Hamilton interval admit a chord matching?

Fix a simple undirected 2-factor $F$ on $n$ vertices. Choose a uniform cyclic ordering, and call its cycle $C$ red and the edges of $F$ blue. Condition on $C$ and $F$ being edge-disjoint, so their union is a simple four-regular Hamiltonian graph. An interval is a nonempty set of consecutive vertices of the cyclic ordering, including intervals crossing the choice of origin.

**Theorem.** Write $t$ for the number of odd cycles of $F$. Uniformly for sequences of such factors satisfying $n^4 2^{-t}=o(1)$, the conditional probability that an interval admits a perfect blue matching is
$$
\frac{4+o(1)}{n}.
$$
The same asymptotic holds if only intervals of four vertices are considered. In particular the result applies to all factors having at least $\delta n$ odd cycles for any fixed $\delta>0$, including triangle factors.

Such an interval is a sufficient certificate for the existence of a second Hamilton cycle. For a proper interval of at least four vertices, take its red path, a perfect blue matching and a distinguished extra edge joining the path's endpoints. Every vertex has degree three. The odd-degree parity theorem gives a second spanning cycle containing the distinguished edge, hence a second path between the same endpoints. An edge parallel to the distinguished edge cannot also lie on a spanning cycle of this order. Replacing the red interval by this path gives a second Hamilton cycle of the original graph. The theorem measures the frequency of this sufficient condition. Sheehan's conjecture asks for a second cycle without imposing the interval criterion. The existence of a second Hamilton cycle in the cycle-plus-triangles subclass also follows from established results. [Smith–Thomason parity and Sheehan's conjecture](https://mail.dwest.web.illinois.edu/regs/extraham.html) · [Cycle-plus-triangles theorem and related chord results](https://doi.org/10.1016/j.jctb.2026.03.001)

A complementary result at the end of this note gives a high-probability positive certificate when the factor has relatively few large odd components.

## Intervals of six or more vertices

Work first with an unconditioned uniform red order. A fixed interval of $2k$ vertices has a uniform vertex set of that size. The number of $2k$-sets supporting a blue perfect matching is at most the number of choices of $k$ of the $n$ blue edges. Thus its probability is at most $B_k=\binom nk/\binom n{2k}$. For $3\le k\le n/32$ and sufficiently large $n$,
$$
\frac{B_{k+1}}{B_k}
=\frac{2(n-k)(2k+1)}{(n-2k)(n-2k-1)}\le\tfrac12.
$$
Summing over $n$ starting positions gives $O(nB_3)=O(n^{-2})$ for this entire range.

For larger $k$ put $q=2k/n$ and independently select every vertex with probability $q$. Conditioning on selecting $2k$ vertices recovers the uniform interval set, at cost at most a factor $n+1$ because $2k$ is a mode of the binomial distribution. If $1/16\le q\le 1/2$, choose at least $n/5$ vertices whose closed blue neighborhoods are disjoint. Greedily choosing a vertex discards at most five vertices within blue distance two. Each chosen center is selected with both neighbors absent with probability $q(1-q)^2\ge1/64$. These independent events each rule out a perfect matching. Thus the conditioned probability per interval is at most $(n+1)(63/64)^{n/5}$.

If $q\ge1/2$, an odd blue cycle of length $h$ contains an even number of selected vertices with probability $(1+(1-2q)^h)/2\le1/2$. Each odd component must have even intersection for the set to be matched. Independence between components gives probability at most $(n+1)2^{-t}$ after conditioning on the size. There are at most $n^2$ intervals. The total probability for all intervals of length at least six is consequently
$$
O(n^{-2})+O(n^3(63/64)^{n/5})+O(n^3 2^{-t})=o(1/n).
$$

## Conditioning on simplicity

Write $D$ for red-blue edge-disjointness. We give the elementary uniform estimate $\Pr(D)=e^{-2}+o(1)$, including the conditioning needed below. Model the ordering by a uniformly random assignment of blue vertices to numbered red positions. Allow also an injection on a fixed bounded number of red positions to be prescribed, provided that no two consecutively pinned positions receive blue neighbors. Every red edge with one pinned endpoint and one unpinned endpoint has probability $O(1/n)$ of being blue. Discard these boundedly many edges.

For the remaining edges let $X$ count red-blue coincidences. For fixed $s$, in its factorial moment $\mathbb E (X)_s$ the disjoint ordered $s$-tuples of available red edges number $n^s+O_s(n^{s-1})$. For each tuple, its coincidence probability is $(2n)^s(1+O_s(1/n))/(n)_{2s}$, since after the pinned vertices and previously chosen endpoints have been excluded, there are $2n-O_s(1)$ directed blue edges available at every assignment. The same estimate holds using the actual denominator $(n-O(1))_{2s}$. Any nondisjoint tuple has $c<s$ path components for fixed $s<n$, with $O_s(n^c)$ choices of their positions. Their $s+c$ vertices embed in the blue graph in $O_s(n^c)$ ways by first selecting an initial vertex of each path and then following blue neighbors. Its coincidence probability is $O_s(n^{-s})$. Thus $\mathbb E (X)_s\to 2^s$ uniformly. The two Bonferroni bounds for $\Pr(X=0)$, followed by letting their fixed truncation orders grow, give $e^{-2}+o(1)$. All bounds are uniform for bounded pinning. For a Hamiltonian blue factor the edge-avoidance asymptotic goes back to Robbins, as discussed by Ferber, Haenni and Jain. [Disjoint Hamilton cycles](https://arxiv.org/abs/2001.01149)

## The leading term

Under $D$ a two-vertex interval cannot be matched. On four consecutive red positions $1,2,3,4$ the only possible perfect matching consists of $13$ and $24$. Call this event $J$. Two disjoint blue edges can be selected in $n(n-3)/2$ unordered ways, since every blue edge meets precisely two others. Accounting for edge assignment and orientation gives
$$
\Pr(J)=\frac{4n(n-3)}{(n)_4}\sim 4/n^2.
$$
Among assignments realizing $J$, all but an $O(1/n)$ fraction avoid additional blue edges between the two pairs. Indeed, after choosing the first blue edge only boundedly many second blue edges have an endpoint adjacent to one of its endpoints. The remaining assignments give admissible pins at the four positions. The bounded-pinning estimate therefore yields $\Pr(J\cap D)=(e^{-2}+o(1))4/n^2$.

There are $n$ four-intervals. To replace their expected count by the probability of at least one occurrence, consider two distinct starts. With disjoint intervals their four required blue edges form a matching, of probability $O(n^{-4})$, giving $O(n^{-2})$ in total. Starts at cyclic distance at most three have at least three distinct required edges. For sufficiently large $n$ these form a union of paths, since they are edges of step two on an unwrapped segment of at most seven consecutive positions. The same embedding bound used above gives $O(n^{-3})$ for each of the $O(n)$ such pairs. Inclusion-exclusion through pairs now gives $(4e^{-2}+o(1))/n$ for at least one four-interval jointly with $D$. Divide by $\Pr(D)$ and add the negligible longer intervals from the first section to obtain the theorem.

## A positive criterion from the longest possible intervals

Suppose $t\ge1$ and write $\ell_1,\ldots,\ell_t$ for the odd cycle lengths. Even components may be arbitrary. A blue-matched set omits a vertex from each odd component, so its size is at most $n-t$. Equality holds precisely when its complement consists of one vertex from each odd component. In this case each odd cycle becomes an even path, while the even cycles are intact.

**Theorem.** Let $t=o(\sqrt n)$ and
$$
p=\frac{t!\prod_{i=1}^t\ell_i}{(n)_t}.
$$
If $np\to\infty$, the number of matchable red intervals of length $n-t$ is $(1+o_{\mathbb P}(1))np$, also conditional on simplicity. If $np\to0$, with probability tending to one there are no matchable intervals of this maximal length.

In particular suppose the entire blue factor consists of $t\to\infty$ odd cycles of equal length and $t=o(\sqrt n)$. Then $np\sim n\sqrt{2\pi t}\,e^{-t}$. Thus for $t=\log n+\frac12\log\log n-\omega(1)$ such certificates exist with high probability, and for $t=\log n+\frac12\log\log n+\omega(1)$ they disappear with high probability. Here the logarithms are natural. The upper regime describes intervals of size $n-t$; other lengths remain possible.

**Proof.** Call a length-$t$ block good if it visits each odd component exactly once. In an unconditioned uniform red order a specified block is good with probability $p$. Write $Y$ for the number of good cyclic blocks. Then $\mathbb EY=np$. Markov's inequality settles $np\to0$. For two disjoint blocks their joint probability is
$$
p^2\frac{(n)_t^2}{(n)_{2t}}\prod_{i=1}^t(1-1/\ell_i)
\le p^2(1+O(t^2/n)).
$$

For two blocks offset by $1\le d<t$, condition on goodness of the first. Its $t$ labels are uniformly ordered, so the set $T$ of the first $d$ labels is a uniform $d$-subset. For the second block to be good, its $d$ fresh positions must receive these labels in some order. The conditional probability is
$$
\frac{d!}{(n-t)_d}\;\mathbb E_T\prod_{i\in T}(\ell_i-1)
\le \frac{d!}{t^d}\frac{(n-t)^d}{(n-t)_d}
\le (1+O(t^2/n))\frac{d!}{t^d}.
$$
The first inequality is Maclaurin's inequality for elementary symmetric means and $\sum_i (\ell_i-1)\le n-t$. The last ratio bound follows by expanding the product of $d\le t=o(\sqrt n)$ factors. For $t\ge2$, the sum of $d!/t^d$ over $1\le d<t$ is at most $3/t$, since after the first term every term is at most $2/t^2$. The sum is empty at $t=1$. Summing over all ordered pairs of starts, including both directions of overlap,
$$
\mathrm{Var}(Y)=O(np)+O(t^2/n)(np)^2.
$$
Chebyshev's inequality gives $Y/(np)\to1$ in probability when $np\to\infty$. Both high-probability conclusions persist under the simplicity conditioning since its probability tends to $e^{-2}$. Taking complements gives the claimed count. In the equal-length case $p=(t!/t^t)(n^t/(n)_t)$, and Stirling's formula gives the stated threshold.

The [exact checker](sheehan_random_intervals.py) enumerates six cycle types on six through nine vertices. It checks matchability by recursively pairing vertices, counts all four-position events, and verifies both the disjoint and overlapping longest-window probabilities as rational numbers.

## The balanced critical window

Suppose that the blue factor consists of $t$ odd cycles of the same length $h=n/t$, where $t\to\infty$ and $t=o(\sqrt n)$. If $np\to\lambda\in(0,\infty)$, then $Y$ converges in distribution to a Poisson variable of mean $\lambda$, both before and after conditioning on edge-disjointness. Consequently, if
$$
t-\log n-\tfrac12\log\log n\longrightarrow c,
$$
the limiting probability of a matchable interval of maximal length $n-t$ is $1-\exp(-\sqrt{2\pi}\,e^{-c})$.

**Proof.** Fix a factorial-moment order $s\ge1$. For $s$ mutually disjoint blocks the joint probability that all are good is
$$
\frac{(t!)^s(h)_s^t}{(n)_{st}}=(1+o(1))p^s.
$$
Indeed $(h)_s^t/h^{st}=1+O_s(t/h)$ and $(n)_t^s/(n)_{st}=1+O_s(t^2/n)$. There are $(1+o(1))n^s$ ordered tuples with gaps of at least one unused vertex between their blocks. Thus these contribute $\lambda^s+o(1)$ to $\mathbb E(Y)_s$. Mutually disjoint tuples containing two blocks that abut account for only $O_s(n^{s-1})$ choices, so their contribution is negligible.

For tuples containing overlaps, list starts around the circle after a gap of at least $t$ between successive starts. Such a gap exists because $st<n$. Group consecutive starts separated by less than $t$ into clusters. With $a$ clusters, the first start in each has at most $n$ possible locations. Up to an order-dependent constant, the other choices are the within-cluster distances $1\le d<t$. Expose the labels of each block in this order. For a fresh disjoint block, conditional on all previously revealed vertices, goodness has probability at most $t!h^t/(n-st)_t=(1+o(1))p$. For an overlapping block, precisely $d$ new vertices are exposed. The common suffix of its good predecessor contains $t-d$ different labels, so these new vertices must take the missing $d$ labels. Their probability is at most
$$
\frac{d!h^d}{(n-st)_d}\le(1+o(1))\frac{d!}{t^d},
$$
uniformly in $d$ and the history. The union of the previously revealed portions of the current cluster is a contiguous segment ending at the predecessor's end, and earlier clusters are disjoint, so these $d$ positions are indeed unexposed. The sum bound from the preceding section gives total contribution $O_s((np)^a(3/t)^{s-a})=o(1)$ whenever $a<s$. This proves the unconditioned factorial-moment limit.

For separated disjoint good blocks, expose their $st$ images. Any two consecutive pinned images belong to different blue components, because they lie in the same good block. The simplicity estimate above remains uniform with $o(n)$ prescribed images if they create no pinned edge coincidence. In its proof the number of red edges with just one pinned endpoint is now $O(st)$, each with coincidence probability at most $2/(n-st)$. For each fixed coincidence moment order $b$, the available red and directed blue edge counts are $n-O(st+b)$ and $2n-O(st+b)$, respectively. Disjoint red tuples again give limit $2^b$, and tuples with fewer than $b$ path components still contribute $O_b(1/n)$ as $n-st\sim n$. Bonferroni therefore gives $\Pr(D\mid\text{pinned images})=e^{-2}+o(1)$ uniformly. The negligible overlapping and abutting contributions remain negligible after intersecting with $D$. Dividing by $\Pr(D)$ proves the same factorial-moment limits under simplicity. These limits characterize the Poisson law, and Stirling's formula gives the final expression.
