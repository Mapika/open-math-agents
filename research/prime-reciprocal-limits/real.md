# An absolute-convergence proof of the two limits

The rational [certificate](certify.py) also gives a proof using only real series. Keep the notation of the [main proof](reciprocal.md). Write $H(z)Q(z)=1-cz+G(z)$, so that $\|G\|_R<\varepsilon$, where $(R,\varepsilon)$ is $(0.74,0.013)$ or $(0.81,0.001)$. The endpoint signs give a real root $t$ by continuity. The following argument works for any such root in the full interval specified in the corresponding registration.

Set $u=|t|/R<1$. At $t$ we have $1-ct+G(t)=0$, so formal division gives
$$
 \frac{H(tX)Q(tX)}{1-X}=ct+E(X),\qquad
 E(X)=\frac{G(tX)-G(t)}{1-X}.
$$
The coefficient at degree $k$ of $E$ is $-\sum_{j>k}G_jt^j$. In the ordinary absolute coefficient norm ($R=1$ in the rescaled variable),
$$
 \|E\|_1\le\sum_{j\ge1}j |G_j| |t|^j
 \le \frac{\|G\|_R}{1-u}.
$$
Indeed $ju^j\le \sum_{i=1}^{j}u^i\le 1/(1-u)$. For modulus four the full interval has $|t|<0.730$ and $|c|>1.370$, $|t|>0.729$, giving $\varepsilon/(1-0.730/0.74)=0.962<1.370\cdot0.729$. For modulus six use $0.805<|t|<0.807$ and $|c|>1.240$, obtaining $\varepsilon/(1-0.807/0.81)=0.270<1.240\cdot0.805$. Thus $\|E\|_1<|ct|$ in both cases.

Consequently $ct+E$ has an absolutely summable inverse, given by the convergent geometric series in $-E/(ct)$ divided by $ct$. The Cauchy product satisfies $\|AB\|_1\le\|A\|_1\|B\|_1$, which justifies convergence of the double series and its product identity.

Put $D(X)=Q(tX)/(1-X)$. Its coefficients are $-\sum_{j>k}q_jt^j$ by the root identity. Their absolute sum is bounded by $\sum_{j\ge1}j q_j |t|^j<\infty$, by the explicit polynomial majorant for $q_j$. Also $D^{-1}=H(tX)(ct+E)^{-1}$ has absolutely summable coefficients $U_j$. At $X=1$ absolute convergence of both series gives $D(1)\sum U_j=1$, hence $\sum U_j\ne0$. Finally
$$
  \frac1{Q(tX)}=\frac{1}{1-X}\sum_{j\ge0} U_j X^j,\qquad
  t^n b_n=\sum_{j=0}^n U_j.
$$
The right side tends to a nonzero constant, yielding $b_{n+1}/b_n\to 1/t$. This simultaneously proves that two distinct roots in the same interval are impossible, by uniqueness of the ratio limit. For the second Lean hypothesis, any absolutely summable factor $D$ satisfying $(1-X)D=Q(tX)$ forces $Q(t)=0$ on evaluating at $1$ and is the same formal quotient. This verifies both analytic hypotheses used in the reductions.
