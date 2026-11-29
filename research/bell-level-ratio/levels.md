# Adding a level to a hierarchy of set partitions

Let $f(x)=e^x-1$ and, for positive integers $h,n$, set $B(n,h)=n![x^n]f^{\circ h}(x)$. For $h/n$ in any compact subinterval of $(0,\infty)$,
$$
 \frac{B(n,h)}{B(n,h+1)}
 =\left(1-\frac1{h+1}\right)^{n-1}
   +O\!\left(\sqrt{\frac{\log n}{n}}\right).
$$
In particular, if $h/n\to c>0$, the ratio tends to $e^{-1/c}$. At $h=n$ this proves Václav Kotěšovec's 2015 conjecture that A139383$(n)\sim e^{-1}$ A261280$(n)$. The two conjectured absolute asymptotics involving decimal leading constants remain open in this argument. [A139383](https://oeis.org/A139383) · [A261280](https://oeis.org/A261280)

## The two definitions count adjacent heights

A tree of height $h$ has one root, nonempty unordered sets of children at every level up to $h$, and $n$ distinctly labeled leaves, all at depth $h$. A single child is allowed. Its exponential generating function is $f^{\circ h}$ by taking nonempty sets of subtrees. For $h=1$ there is exactly one hierarchy. Collapsing the parents of the leaves gives the recurrence $B(n,h+1)=\sum_{i=1}^n S(n,i)B(i,h)$, where $S(n,i)$ is a Stirling number of the second kind. This identifies Kruchinin's recurrence for A139383. Alternatively, at the root choose the block containing the last label and recursively partition the remaining labels. For $m+1$ available labels, the distinguished block of size $i+1$ can be chosen in $\binom mi$ ways. Each block carries one hierarchy of the preceding height. The recursion terminates after at most the number of available labels; hence the fuel cutoff in the second registered recurrence gives the same number. Starting its height counter at zero with the one-level tree gives A261280$(n)=B(n,n+1)$, while A139383$(n)=B(n,n)$ for $n\ge1$. These iterated-series identifications were recorded by Alois Heinz in 2015. [Registered recurrences](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a139383.lean)

## Ordered leaves and independent gap levels

Put $N=n-1$. Choose $U=(U_1,\ldots,U_N)$ independently uniformly from $\{1,\dots,h\}$. Regard the $n$ leaves as ordered and $U_i$ as the first level at which leaves $i$ and $i+1$ enter different children. An arbitrary word specifies exactly one plane hierarchy: at level $s$ its blocks are the intervals cut at all gaps with $U_i\le s$. Keeping unchanged blocks through a level supplies their unary vertices. Let $d_v$ be the number of children of an internal vertex and put
$$
 W(U)=\prod_v \frac{2^{d_v-1}}{d_v!},\qquad 0<W(U)\le1.
$$
In ordinary coefficient extraction from $f^{\circ h}$ each ordered node has weight $1/d_v!$. Equivalently, each unordered hierarchy on labeled leaves has precisely $\prod_v d_v!$ plane orderings. Since $\sum_v(d_v-1)=N$, we obtain the exact identity
$$
 B(n,h)=n!\,(h/2)^N\,\mathbb E_h W.
$$

The weight depends only on the ordered pattern of occupied levels. Deleting an unused level suppresses unary nodes. Fixing one vacant level in a word on $H=h+1$ levels and compressing the height labels therefore leaves the weight unchanged. If $D$ is the fraction of the $H$ levels that are empty, double counting yields
$$
 \frac{B(n,H-1)}{B(n,H)} =
 \frac{\mathbb E_H[WD]}{\mathbb E_H[W]}.
$$
Indeed, in the weighted sum, every one of the $H$ levels has vacant-word sum exactly equal to the total word weight on $H-1$ levels. This equality uses order-preserving relabeling when removing the chosen level.

## Lower bound on the mean weight

For a vertex with $r+1$ children, $r$ gaps split there. The inequality
$$
 -\log\frac{2^r}{(r+1)!}\le \binom r2\log(3/2)
$$
follows by multiplying $(s+1)/2\le(3/2)^{s-1}$ for $1\le s\le r$. Let $J$ count pairs of gaps splitting at the same vertex. Two gaps at distance $d$ split together precisely when their levels are equal and all $d-1$ intervening levels are at least that common value. On $H$ levels this has probability
$$
 H^{-2}\sum_{j=1}^H(j/H)^{d-1}
 \le \frac1{Hd}+\frac1{H^2}.
$$
The inequality follows by comparing the right-endpoint sum of the increasing function $x^{d-1}$ with its integral. Thus $\mathbb E J\le (N/H)(1+\log N)+ N^2/(2H^2)$ for $N\ge1$. Jensen's inequality gives the useful bound
$$
 \mathbb E W\ \ge\ \exp\{-\log(3/2)[(N/H)(1+\log N)+N^2/(2H^2)]\}.
$$
In particular, for $H/n$ bounded above and bounded away from zero the reciprocal of $\mathbb E W$ grows at most polynomially.

## Empty levels under the weighted distribution

Before weighting, $\mathbb E D=(1-1/H)^N$. Changing a single gap level can alter the number of empty levels by at most one, since a vacancy can be filled and at the same time another vacancy can be created. The bounded-differences inequality gives
$$
 \Pr(|D-\mathbb E D|>u)\le 2\exp(-2H^2u^2/N).
$$
Under the probability distribution proportional to $W$ the same upper bound is multiplied by at most $1/\mathbb E W$, since $W\le1$. Taking $u=C\sqrt{\log n/n}$ with $C$ large enough for the specified compact interval makes that tail $O(n^{-2})$. Since $0\le D\le1$, its weighted expectation differs from $(1-1/H)^N$ by $O(\sqrt{\log n/n})$. The exact adjacent-height identity now gives the assertion. [McDiarmid's bounded-differences inequality](https://doi.org/10.1017/CBO9781107359949.008)
