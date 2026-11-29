# The longest rows suffice at the exact Honaker bound

Let $t(v)=v(v+1)/2$, $s=\lfloor n/3\rfloor$, $m=n-s$, $N=t(n)-t(s)$, and $Q=\lceil t(N)/m\rceil$, for $n\ge1$. By the [maximizer calculation](generating.md), $Q$ is the Keith–McCranie lower bound. Suppose the $m$ rows of sizes $s+1,\ldots,n$ have been filled with globally distinct positive integers, each summing to $Q$. **Every such filling extends to all the short rows at the same sum**, preserving every existing entry. Hence the [Honaker conjecture](https://oeis.org/A047837) is equivalent to the existence of just the long rows.

Write $D=mQ-t(N)$, so $0\le D<m$. If the long labels in increasing order are $a_1<\cdots<a_N$, then $a_j\ge j$ and $\sum_j(a_j-j)=D$. In particular the largest is at most $N+D$. At most one long entry exceeds $N+s$, since each such entry contributes at least $s+1$ to the excess, while $D<m\le2s+2$. This also describes a finite search space for the unresolved core: the displacement list $a_j-j$ is a nondecreasing sequence of nonnegative integers of sum $D$.

Suppose first $s\ge3$. Fill rows $i=s,s-1,\ldots,2$ in order. Let $P_i=t(n)-t(i-1)$, so exactly $P_i-i$ entries have been used before starting row $i$. Choose the $i-2$ smallest unused positive entries. Each is at most $P_i-2$ by counting. All earlier short-row entries chosen in this way are below $P_i$, because the earlier thresholds were smaller. Thus at most $B_i=1+2(s-i)$ used labels above $P_i$ can block any new choice: at most one comes from the long rows, and at most two come from each earlier short-row completion.

We claim that the remaining deficit $d$ satisfies $d\ge 2P_i+2B_i+3$. Indeed $d\ge Q-(i-2)(P_i-2)$. For the first short row, $P_s=N+s$ and
$$
t(N)/m-sP_s=((n+1-3s)N+n+s+1)/4-s^2\ge (5s+1)/4,
$$
since $N=m(n+s+1)/2\ge s(4s+1)$ and $n\ge3s$. (The inequality uses $n+s+1\ge4s+1$.) Hence $Q-sP_s+2(s-2)\ge5$. For each decrement with $2\le i<s$,
$$
(i+1)P_{i+1}-iP_i=P_i-i(i+1)\ge P_s-s(s+1)\ge3s^2+s\ge6 .
$$
Consequently $Q-iP_i\ge4+6(s-i)\ge 5+4(s-i)$ when $i<s$, proving the claim.

For $v=1,\ldots,B_i+1$, the pair $P_i+v,\ d-P_i-v$ has both members strictly greater than $P_i$, and its smaller member is strictly below $d/2$. The pairs are disjoint. At most $B_i$ of them contain used entries, leaving one to finish the row. Both members are below $Q$. Every other entry in a completed row of length at least two is also below $Q$, leaving $Q$ itself for the singleton.

If $s=2$, only row 2 needs a pair. For $n=6$, $(N,D,Q)=(18,1,43)$, and $21+22=43$ avoids all long labels. For $n=7$, $(N,D,Q)=(25,0,65)$, and $32+33=65$ works. For $n=8$, $(N,D,Q)=(33,3,94)$ and $46+48=94$ works. When $s=1$ only the singleton remains, and when $s=0$ all rows were given.

It remains to find a long-row filling for each $n$. The growing number of prescribed part sizes, and the freedom to choose a displacement partition of $D$, distinguish this finite core from results for fixed proportional part sizes in an entire interval. [Hoory and Kotlar, Theorem 1.11](https://arxiv.org/html/2605.06071v1).
