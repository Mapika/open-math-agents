# Divisible orderings of consecutive integers of the same decimal width

Murthy's triangular row of index $n$ consists of the $n$ consecutive positive integers from $T(n-1)+1$ to $T(n)$, where $T(n)=n(n+1)/2$. The question is whether some ordering concatenates to a decimal multiple of $n$. The original sequence chooses the smallest such concatenation and substitutes zeros when there is none. [A096135](https://oeis.org/A096135) and [A096136](https://oeis.org/A096136).

**Theorem.** Every interval of $n\ge1$ consecutive positive integers whose entries have the same decimal width has a divisible ordering. Consequently, among triangular rows $1$ through $X$, at most $\lfloor\log_{10}T(X)\rfloor$ can require any further argument. In particular, the proportion of rows with a divisible ordering tends to one.

Let $B$ be a positive even base and set $S_n(B)=\sum_{i=0}^{n-1} B^i$, $W_n(B)=\sum_{i=0}^{n-1}iB^i$. We first construct an offset $c$ with $W_n+cS_n\equiv0\pmod n$. For each prime power $p^a$ exactly dividing $n$, if $p\nmid B-1$, take $c\equiv B/(B-1)\pmod{p^a}$. Multiplying the desired congruence by the unit $B-1$ gives zero by the identity $(B-1)W_n=nB^n-BS_n$.

Suppose instead $p\mid B-1$. Then $p$ is odd. For every $b\equiv1\pmod p$, the sums $S_p(b),W_p(b)$ are divisible by $p$, since their reductions are $p$ and $p(p-1)/2$. Grouping an index as $pj+i$ gives
$$
S_{pm}(b)=S_p(b)S_m(b^p),\qquad
W_{pm}(b)=W_p(b)S_m(b^p)+pS_p(b)W_m(b^p).
$$
Induction on $a$, with $n=pm$ and $b^p\equiv1\pmod p$, now shows $p^a$ divides both sums whenever $p^a$ divides $n$. The base $a=0$ is immediate. Any $c$ works on this prime power. The Chinese remainder theorem combines the local choices, including the vacuous case $n=1$.

For a width-$d$ interval take $B=10^d$. For each position $i=0,\dots,n-1$ counted from the right, use the unique member of the interval congruent to $i+c\pmod n$. These choices exhaust the interval. The concatenation equals the sum of the chosen entries times $B^i$, which is congruent to $W_n+cS_n$. Its positive entries therefore give a qualifying row permutation.

Finally, if a triangular row has two widths, at least one positive power $10^j$ satisfies $T(n-1)+1<10^j\le T(n)$. Different rows give disjoint intervals and hence different powers. Through row $X$ there are at most $\lfloor\log_{10}T(X)\rfloor$ such powers. This leaves the rows crossing a decimal threshold open.
