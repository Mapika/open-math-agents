# Convergence for every fixed depth of the Conway–Grytczuk recurrence

**Theorem.** Fix an integer $d\ge2$, write $A^b$ for $b$-fold composition, and set $A(1)=A(2)=1$. For $n\ge3$ let
$$
 A(n)=A(A^d(n-1))+A(n-A^d(n-1)).
$$
Then $A(n)/n$ converges to the unique positive solution $\alpha$ of $\alpha+\alpha^d=1$.

Isgur and Rahman posed this convergence question for the fixed parameters $(d,0,1)$. They established slow growth, unboundedness and the generalized Fibonacci anchors that determine the only possible limit. Grytczuk studied the depth-two instance. Cloitre, Ma and Zhang proved its limit with a sharp error order using Pascal words. Below we use their last-occurrence method and Pascal replacement identity, and derive the word and the necessary stream boundaries at arbitrary depth. At depth three the theorem gives Cloitre’s A095769 conjecture. [Isgur–Rahman, Proposition 1, Theorem 2.1 and the question following it](https://doi.org/10.37236/583) · [Grytczuk (2004)](https://doi.org/10.1016/j.disc.2003.10.022) · [Cloitre–Ma–Zhang, fixed-depth comparison and Pascal-word appendix](https://arxiv.org/abs/2611.15815) · [A095769](https://oeis.org/A095769)

A second route to convergence comes from Benoît Cloitre’s scaling lemma for commuting complementary maps. He applies it to the Mallows–Conway recurrence with lag two and to the classical Conway sequence. In the present fixed-depth family the scaling limit $f$ has complementary maps $f^d$ and $\mathrm{id}-f^d$. The recurrence makes $f$ commute with the latter, allowing the lemma to be applied to the two maps. The word construction below gives, in addition, the exact finite difference words and frequency lists at every depth. [Cloitre, *On the Mallows–Conway Sequence*, Lemma 2 and Theorem 3](https://oeis.org/A005229/a005229.pdf)

## Frequency and difference words

Set $g_i=i+1$ for $0\le i<d$ and $g_i=g_{i-1}+g_{i-d}$ for $i\ge d$. Write $T(k)$ for the last occurrence of $k$, $T(0)=0$, and $\mu(k)=T(k)-T(k-1)$. The increments $\Delta A(n)=A(n)-A(n-1)$ for $n\ge2$ are binary. The anchor result gives $A(g_i)=g_{i-1}$ and $A(g_i+1)=g_{i-1}+1$ for $i\ge1$, so $T(g_{i-1})=g_i$. In the notation of Isgur and Rahman, $g_i=E_{d+i}$. The second equality is induction hypothesis 3 established in their proof of Theorem 2.1. [Isgur–Rahman](https://doi.org/10.37236/583)

For $k\ge2$ the last occurrence satisfies
$$
 T(k)=A^{d-1}(k)+T(k-A^d(k)).                                      \tag{1}
$$
For $k=2$ this says $3=1+2$. To prove it inductively put $z=A^{d-1}(k)$, $v=A^d(k)$ and $s=z+T(k-v)$. Each iterate has binary increments. If $v$ increases, $z$ increases and $k-v$ stays fixed; otherwise $k-v$ increases. Thus $s>T(k-1)$ by the preceding instance of (1). At $n=T(k)+1$ the defining recurrence gives $A(n-z)=k+1-v$, hence $T(k)\ge s$. Strict inequality would imply $A(s)=A(s+1)=k$, but then the recurrence at $s+1$ gives $A(s+1)=v+A(T(k-v)+1)=k+1$.

Subtracting successive instances of (1) gives the following rule for $k\ge3$. Start at level $b=0$ with a difference bit at index $k$. Whenever the bit read at level $b$ is 1, read the next bit at level $b+1$ if $b+1<d$. The index of a read at level $b$ is $A^b(k)$, with $A^0(k)=k$. If all $d$ bits are 1, output $\mu(k)=1$. If the first zero is at level $b$, consume the next frequency $\mu(k-A^d(k))$ from a queue. Output this frequency plus one if $b=d-1$, and copy it unchanged otherwise. Indeed $A^b(k)$ advances precisely when all preceding bits are 1. The queue index advances precisely when $A^d(k)$ stays fixed.

For $l\ge1$ put $r=l+d-1$. Denote the difference word on $(g_r,g_{r+1}]$ by $S_l$, and the frequency list on $(g_{r-1},g_r]$ by $N_l$. The anchors show that replacing a frequency $h$ of $N_l$ by $10^{h-1}$ gives $S_l$, since a new value first increases by one and then repeats. To produce $N_l$, the respective difference inputs are $S_{l-1-b}$ for $b=0,\ldots,d-1$, interpreted at their actual anchor intervals also for nonpositive subscripts. The queue is $N_{l-1}$. These assertions follow from $A(g_i)=g_{i-1}$ and unit increments. In particular $k-A^d(k)$ runs from $g_{r-2}$ to $g_{r-1}$, using $g_i-g_{i-d}=g_{i-1}$. At $l=1$ its initial endpoint is $d-1$ directly, since $A^d(d)=1$.

## Initial intervals and Pascal words

For indices $-(d-2)\le h\le0$, the difference input $S_h$ consists of a singleton 1, since it is taken between consecutive initial anchors $g_i,g_{i+1}$ with $1\le i\le d-1$. For $h=-(d-1)$ this singleton is 0, namely $\Delta A(2)$. In these statements $A(n)=n-1$ for $2\le n\le d+2$, by the anchor identities. The queue $N_0$ is the singleton $\mu(d)=1$.

For every $1\le l\le d$, we have $S_l=1^l0$ and $N_l=[1]^{l-1}[2]$. For $l=1$ all inputs are singleton ones except the last bit, which is zero, so $N_1=[2]$. For $2\le l\le d$, the positive-subscript input at level $b<l-1$ is $1^{l-1-b}0$ by induction; the remaining inputs are singleton ones. The first event therefore emits 1 and consumes no queue entry. The residual nonempty streams are $1^{l-2-b}0$ for $0\le b\le l-2$. Their zeros occur in successive events, from the deepest of these levels back to level zero, so all remaining outputs copy $N_{l-1}$. This proves the formulas including the boundary $l=d$.

Use $W(m,0)=0$, $W(m,m)=1$ for $m\ge1$, and
$W(m,j)=W(m-1,j)W(m-1,j-1)$ for $0<j<m$. Set $W(0,0)=0$. Words outside $0\le j\le m$ are empty, and binomial coefficients with an invalid lower or negative upper argument are zero. For $j\ge1$ let $V(m,j)$ be the list of lengths of a 1 and the zeros that follow it in $W(m,j)$, one length for every 1, with the empty list for an empty word. Thus $|W(m,j)|=\binom mj$; for $j\ge1$ the counts of ones and zeros are respectively $\binom{m-1}{j-1}$ and $\binom{m-1}j$.

We use the following Pascal replacement rule, as at depth two. For $m\ge2$ and $1\le j\le m$, read $W(m-1,j-1)$ and emit 1 at each 1. At each zero consume the next entry of $V(m-1,j)$ and emit that entry plus one. The output is $V(m,j)$ and the queue is exhausted. For $j=1$ it is $[m]$, and for $j=m$ it is $[1]$. For $1<j<m$, split the input into $W(m-2,j-1)W(m-2,j-2)$ and the queue into $V(m-2,j)V(m-2,j-1)$. The first component uses exactly $\binom{m-3}{j-1}$ entries, and applying the identity one row lower to both components gives $V(m-1,j)V(m-1,j-1)=V(m,j)$. The first interior entry $m=3,j=2$ follows directly from input $10$ and queue $[1]$. The gap lists concatenate because each nonempty component here starts with a 1. [Cloitre–Ma–Zhang, Pascal-word appendix](https://arxiv.org/abs/2611.15815)

## The word for arbitrary depth

Put $m=l-(d-1)j$ in a block of index $j$ and put $R(m,j)=\sum_{a=1}^{d-1}\binom{m-a}j$. The full difference word is
$$
 S_l=\prod_{j=\lfloor l/d\rfloor}^{0}1^{R(m,j)}W(m,j),               \tag{2}
$$
with decreasing $j$. For $l\ge d-1$ the corresponding frequency list has blocks $[1]^{R(m,j)}V(m,j)$ for positive $j$, followed by $[1]^{d-2}[2]$. For $1\le l<d$ formula (2) has only its $j=0$ block with $R=l$ if $l<d-1$ and $R=d-1$ otherwise. At $l=d$ its leading $j=1$ block adds a single 1. These agree with the initial intervals.

For the induction take $l>d$, so all $d$ incoming words have positive subscripts. For $j\ge1$ in the target range let $H_b=W(m-b-1,j)$ for $0\le b\le d-2$ and $L=W(m-1,j-1)$. Here $m\ge j$ and $m\ge2$. Define $|H|_1$ and $|H|_0$ to be the counts of its two letters. The proposed pieces of the inputs for group $j$ are
$$
\begin{aligned}
 b<d-1:\quad&
 1^{\sum_{h>b}|H_h|}\ H_b\ 1^{\,|L|+\sum_{h<b}|H_h|_1},\\
 b=d-1:\quad&1^{\sum_h|H_h|_1}\ L,\\
 \text{queue}:\quad&[1]^{\sum_h|H_h|_0}\ V(m-1,j).
\end{aligned}                                                       \tag{3}
$$
Each sum over $h$ here ranges over $0\le h\le d-2$, with the indicated restrictions.

To check the joins for $b<d-1$, its incoming word at $j$ is $H_b$, preceded in (2) by $\sum_{s=b+2}^{b+d}\binom{m-s}j$ ones. The part before $H_b$ inside (3) supplies terms $b+2\le s\le d-1$. The terminal run of the preceding piece $j+1$ supplies exactly $d\le s\le d+b$: its parameter is $m'=m-(d-1)$, its $|L'|$ is $\binom{m-d}j$, and $|H'_h|_1=\binom{m-d-h-1}j$ for $h<b$. At the highest index $J=\lfloor l/d\rfloor$ these last terms vanish since $m-d<J$. Thus padding at the top changes nothing. The last level in (3) is its entire block at $j-1$, since $l-d-(d-1)(j-1)=m-1$. Its initial run has $\sum_h\binom{m-h-2}{j-1}$ ones. The queue likewise uses its entire positive block at $j$ of $N_{l-1}$, since $\sum_h|H_h|_0=R(m-1,j)$.

Process the phases indexed $h=d-2,d-3,\ldots,0$. In phase $h$ the only variable letters are those of $H_h$ at level $h$. Each earlier level reads one 1 per letter of $H_h$, and each later level reads one 1 per 1 in $H_h$. Every zero in $H_h$ consumes a unit from the queue and copies it because $h<d-1$. Every 1 passes through all levels and emits 1. Thus all phase outputs together give exactly the $\sum_h |H_h|=R(m,j)$ initial ones. The remaining bits in the first $d-1$ levels are all ones. Reading $L$ at the last level with queue $V(m-1,j)$ gives $V(m,j)$ by the replacement rule.

After the $j=1$ group the unused input at level $b<d-1$ is $1^{d-2-b}0$: apply the same join calculation at $j=0$. Its full run is $\sum_{s=b+2}^{b+d}\binom{l-s}{0}$; the preceding piece supplies precisely the summands for $d\le s\le d+b$. The other $d-2-b$ summands are all one because $l>d$. This also covers short incoming words whose terminal run has fewer than $d-1$ ones. The last level is exhausted, and the queue ends in $[1]^{d-2}[2]$. The remaining events encounter one zero at a time, starting at level $d-2$ and working upwards, so they copy the queue exactly. This exhausts the streams and proves (2) by decoding. All truncated words in (3) have positive index $j$ and use the zero binomial convention, or are the valid $L$; in particular a top group with $m=j$ uses the one-letter last-level word $L$.

## Convergence

With $B_j=\binom{l-(d-1)j}j$ and $D_l=\sum_j B_j$, the ratio of consecutive positive shell sizes is
$$
 \frac{B_{j+1}}{B_j}=
 \frac{l-dj-d+1}{j+1}
 \prod_{h=0}^{d-2}\frac{l-dj-h}{l-(d-1)j-h}.
$$
Every factor decreases with $j$ over this range. At $j/l\to x\in(0,1/d)$ the ratio tends to
$f(x)=(1-dx)^d/(x(1-(d-1)x)^{d-1})$. It strictly decreases from infinity to zero, as seen from the displayed product. Denote its unique level 1 by $x_0$. For any sufficiently small $\epsilon>0$, beyond $(x_0+\epsilon/2)l$ successive ratios are uniformly bounded above by a constant less than 1. Thus $\sum_{j\ge(x_0+\epsilon)l} B_j/D_l\to0$ geometrically; inverse ratios give the other tail. A mode $j_l$ has $j_l/l\to x_0$. For any fixed $t$ each $B_{j_l+s}/B_{j_l}\to1$ for $0\le s\le t$, so $\limsup_l\max_j B_j/D_l\le1/(t+1)$. Consequently a single block has negligible relative size.

Let $\delta=(1-dx_0)/(1-(d-1)x_0)$. The equation $f(x_0)=1$ gives $\delta^d=x_0/(1-(d-1)x_0)=1-\delta$, so $\delta=\alpha$. If $j/l\to x_0$, the quotient $\binom{m-a}j/B_j$ tends to $\alpha^a$ for every $1\le a\le d-1$, while $\binom{m-1}{j-1}/B_j\to1-\alpha$. Hence the proportion of ones within a full such block tends to
$$
 \frac{1-\alpha+\sum_{a=1}^{d-1}\alpha^a}
      {1+\sum_{a=1}^{d-1}\alpha^a}=\alpha.
$$
The convergence is uniform as the scaled indices approach $x_0$, by the finite product formulas. Each block has length at most $d B_j$. By concentration the sum of the absolute discrepancies in the whole blocks (one count minus $\alpha$ times length, in absolute value) is $o(D_l)$. A partial last block contributes at most $d\max_jB_j=o(D_l)$, uniformly over the cut. Thus every prefix of $S_l$ has discrepancy $o(D_l)$.

At the left anchor $g_r$ the ratio $A(g_r)/g_r=g_{r-1}/g_r$ tends to $\alpha$. For instance $D_l$ counts tilings of lengths 1 and $d$, with generating function $1/(1-z-z^d)$, and $g_r=D_{r+d-1}$. Its simple positive pole $\alpha$ is the unique pole of least modulus by equality in the triangle inequality. Since $D_l\le |S_l|=g_{r+1}-g_r\le g_r$, adding a prefix to the anchor gives $A(n)-\alpha n=o(g_r)$ throughout $g_r<n\le g_{r+1}$. This proves convergence for each fixed depth. [Direct recurrence and stream verifier](verify.py)
