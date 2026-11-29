# The sharp interval error for fixed-depth Conway recurrences

Fix an integer $d\ge2$ and consider the Isgur–Rahman recurrence and anchors $g_i$ in the [fixed-depth word formula](fixed-depth.md). Let $\alpha$ be the positive root of $\alpha+\alpha^d=1$. As $r\to\infty$,
$$
 \max_{g_r\le n\le g_{r+1}}|A(n)-\alpha n|
   \asymp_d \frac{g_r}{\sqrt{\log g_r}}.
$$
Consequently $0<\limsup_{n\to\infty}\sqrt{\log n}\,|A(n)/n-\alpha|<\infty$. The depth-two statement is Cloitre–Ma–Zhang’s Theorem 22. The lower bound follows the same long-run principle. At arbitrary fixed depth the run and the discrepancy of each complete block are given by the general word formula. Cloitre has also obtained an upper bound of this order for the different lag-two Mallows–Conway recurrence. [Cloitre–Ma–Zhang](https://arxiv.org/abs/2611.15815) · [Cloitre, Theorem 5](https://oeis.org/A005229/a005229.pdf)

Write $l=r-d+1$, $m=l-(d-1)j$, $B_j=\binom mj$ and $D_l=\sum_j B_j$, for $0\le j\le\lfloor l/d\rfloor$. Put $x_0\in(0,1/d)$ for the unique point where
$$
 f(x)=\frac{(1-dx)^d}{x(1-(d-1)x)^{d-1}}=1.
$$
The shell sizes satisfy the following bounds with constants depending only on $d$:
$$
 \max_j B_j\asymp\frac{D_l}{\sqrt l},
 \qquad \sum_j |j-lx_0| B_j=O(D_l\sqrt l).                       \tag{1}
$$

To see this directly, write $R_j=B_{j+1}/B_j$ whenever both shells exist. The finite product for $R_j$ in the word formula gives $\log R_j=\log f(j/l)+O(l^{-1})$ uniformly in a fixed closed neighborhood of $x_0$ inside $(0,1/d)$. The derivative of $\log f$ is strictly negative there: $f=((1-dx)/x)((1-dx)/(1-(d-1)x))^{d-1}$ and both positive factors have strictly negative derivative. On that neighborhood its derivative lies between two strictly negative constants. The ratios decrease throughout their range, so a mode $j_*$ satisfies $j_*=lx_0+O(1)$. Summing logarithmic ratios from the mode gives, for $|s|\le\eta l$ with a sufficiently small fixed $\eta>0$,
$$
 -C(s^2/l+1)\le\log(B_{j_*+s}/B_{j_*})\le C-cs^2/l.
$$
Indeed the $i$-th outward step has a log ratio between $-C i/l-O(1/l)$ and $-c i/l+O(1/l)$, using inverse ratios on the left. Outside this central range, monotonicity makes each shell at most $O(B_{j_*}e^{-c' l})$. Summing the estimates, with the lower estimate on $|s|\le\sqrt l$, gives $D_l\asymp B_{j_*}\sqrt l$. Weighting the Gaussian upper estimate by $|s|+1$ gives $O(lB_{j_*})$ and proves (1).

The block at $j\ge1$ is a run of $R=\sum_{a=1}^{d-1}\binom{m-a}j$ ones followed by a Pascal word of length $B_j$ with $jB_j/m$ ones. Its discrepancy (ones minus $\alpha$ times length), divided by $B_j$, is
$$
 (1-\alpha)\sum_{a=1}^{d-1}\frac{\binom{m-a}j}{\binom mj}
       + \frac{j}{m}-\alpha.
$$
On the same central range the $a$-th quotient equals $(1-j/m)^a+O(l^{-1})$ uniformly by the finite product. The resulting smooth function of $x=j/l$ vanishes at $x_0$, since $1-j/m$ at $x=x_0$ equals $\alpha$ and $\alpha^d=1-\alpha$. Its absolute value there is at most $C(|j-lx_0|+1)/l$. All remaining blocks have length at most $d B_j$, including $j=0$. The Gaussian tails and (1) therefore bound the sum of absolute complete-block discrepancies by $O(D_l/\sqrt l)$. A partial block costs at most $d\max_jB_j$ and satisfies the same estimate.

The anchor discrepancy is exponentially small **relative to** $g_r$. Indeed $g_r=D_{r+d-1}$ and $\sum_{l\ge0}D_lz^l=(1-z-z^d)^{-1}$ has $\alpha$ as a simple pole and no other pole on its circle of convergence. Taking any radius strictly between $\alpha$ and the modulus of the next pole after subtracting the principal part gives $g_{r-1}-\alpha g_r=O(g_r\theta^r)$ for some $\theta<1$. Also $D_l\asymp_d g_r$ and $\log g_r\asymp_d l$. The upper bound follows from the prefix estimate.

At the mode the very first summand in the run length gives $R\ge\binom{m-1}{j_*}=(1-j_*/m)B_{j_*}\sim\alpha B_{j_*}$. The errors $A(n)-\alpha n$ at the two ends of this run differ by $(1-\alpha)R$. Thus one of their absolute values is at least $(1-\alpha)R/2$. Both endpoints lie in the same anchor interval, proving the lower bound by (1).
