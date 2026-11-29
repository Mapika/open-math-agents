# A linear error bound for Honaker's triangle

Write $H(n)$ for the minimum common sum of $n$ rows of lengths $1,\ldots,n$ with globally distinct positive integer entries. Put $t(v)=v(v+1)/2$, $N_j=t(n)-t(n-j)$ and $L(n)=\max_{1\le j\le n}\lceil t(N_j)/j\rceil$. We prove for every $n\ge1$ that
$$
0\le H(n)-L(n)\le 5n+7.
$$
Consequently $H(n)=4n^3/27+2n^2/9+O(n)$. Keith and McCranie's lower-bound analysis and Barker's empirical generating function concern $L(n)$. The pointwise conjecture $H(n)=L(n)$ is open. [Honaker's problem](https://oeis.org/A047837) · [Keith's bound](https://oeis.org/A047873) · [earlier discussion](https://puzzling.stackexchange.com/questions/110345/adding-rows-of-blanks).

**The maximizing index.** The $j$ longest rows use $N_j$ distinct positive integers, so $H(n)\ge L(n)$. Let $s=\lfloor n/3\rfloor$ and $m=n-s$. The maximum before rounding is attained at $j=m$. Indeed, eight times the unrounded objective is $j(2n+1-j)^2+2(2n+1-j)$. Its forward difference at $j$ is $(2n-j)(2n-3j)-j-2$. For $j<n$ with $3j<2n$ this is nonnegative since $2n-j\ge j+2$. For $2n\le3j$ it is negative. The ceiling preserves the maximum. When $n=2$ the permissible two longest rows attain the maximum; $n=1$ has value one by the sequence convention. Evaluating at an integer within one of $(2n+1)/3$ gives $L(n)=(2n+1)^3/54+O(n)$ by expansion of the cubic about its critical point.

**The long rows.** Assume $n\ge6$, so $s\ge2$. In each of the $m$ rows of lengths $s+1,\ldots,n$, reserve two places, and distribute the labels $1,\ldots,M$ with $M=N_m-2m$ among the other places. One may do so with maximum partial sum at most $L(n-2)+m-1$. To see this, choose a partition minimizing the sum of squares of its group sums. Draw an arrow from the owner of any label $u>1$ to the owner of $u-1$. Across an arrow the group sum drops by at most one, since otherwise swapping the two labels reduces the potential. Starting from a group of maximum sum, the reachable groups own an initial segment of labels. If $j$ groups are reached, their average is at most $L(n-2)$ since they occupy at most as many places as the $j$ longest rows of lengths $1,\ldots,n-2$. Every reachable sum differs from the maximum by at most $j-1$, by a shortest path. This proves the partial-sum bound.

We need the loss from reserving two places. Set $j=(n-2)-\lfloor(n-2)/3\rfloor$, the maximizing index for $n-2$, so $m-2\le j\le m$. The $j$ longest shortened rows occupy $N_j-2j$ places. The identity
$$
t(N_j-2j)/j=t(N_j)/j-2N_j+2j-1
$$
gives $L(n-2)\le L(n)-2N_j+2j-1$. Since $N_m-N_j\le 2(s+2)$ and $m\ge2s$, it follows that $L(n-2)+2M\le L(n)+7$.

Take $Q=L(n)+5n+7$. In each long row the remaining deficit $d$ is therefore at least $2M+4n+1$. The pairs $(M+v,d-M-v)$, $1\le v\le2n$, are pairwise disjoint and have both members strictly above $M$. They are strictly below $Q$. Fewer than $2n$ previous completion entries can block such pairs, so each long row can be completed successively.

**The short rows.** Fill rows in decreasing order $i=s,s-1,\ldots,2$, and write $P_i=t(n)-t(i-1)$. Precisely $P_i-i$ entries have already been used. Put the $i-2$ smallest unused positive integers into the current row; each is at most $P_i-2$. Every previously used entry above $P_i$ was chosen in an earlier completion pair. In fact the initial long labels are at most $M<P_i$, while the earlier short-row small entries were bounded by their earlier, smaller values of $P_i$.

For $i<s$ one has $(i+1)P_{i+1}-iP_i=P_i-i(i+1)\ge0$ since the rows of lengths $i,\ldots,2i$ are present. Also $P_s=N_m+s$, $N_m=m(n+s+1)/2\ge4s^2$, and
$$
\frac{t(N_m)}m-sP_s
=\frac{(n+1-3s)N_m+n+s+1}{4}-s^2\ge0.
$$
Thus $iP_i\le L(n)$ throughout. The deficit in row $i$ is at least $Q-(i-2)P_i\ge2P_i+5n+7$. There are again $2n$ mutually disjoint candidate pairs, now with smaller members $P_i+1,\ldots,P_i+2n$. Fewer than $2n$ previously used labels above $P_i$ come from completion pairs, leaving a free pair. The singleton row finally receives $Q$, greater than every entry already used. For $n\le5$ the same upper inequality follows, for example, by the two-place construction on all rows except the singleton: its bound is $L(n-2)+(n-2)(n-1)+5n$ for $n\ge2$, with $L(0)=0$. Directly at $n=2,3,4,5$ one checks $L(n-2)+(n-2)(n-1)\le L(n)+7$; the singleton case is immediate.
