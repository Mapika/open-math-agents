# Optimal landings, prescribed overshoot and neighboring starting states

In Wechsler’s Integer Lunar Lander a move chooses a new integer velocity within one of the old velocity, then adds the new velocity to the altitude. The destination is altitude and velocity zero. We answer the question about crashing and verify Hasler’s correction to Sloane’s eight-neighbor conjecture. The earlier unrestricted time formula appears in Schoeters’s Corollary 4. Bekos and collaborators developed the one-dimensional fixed-time reachable interval and a no-crash argument for the Indianapolis track in 2016. The merged formal proof by xor2k establishes Sloane’s nonnegative-coordinate time formula and gives the unrestricted lower-bound invariant used below. [OEIS A360923](https://oeis.org/A360923) · [Bekos et al., pp. 6:5–6:7](https://doi.org/10.4230/LIPIcs.FUN.2016.6) · [Schoeters, pp. 103–104](https://jschoete.github.io/assets/doc/phd.pdf) · [xor2k’s Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/55932).

## Exact cost of visiting a prescribed depth

Let $v$ be the signed upward velocity, $z$ the starting altitude and $d=\max(0,-v)$. A safe landing exists exactly when $z\ge d(d-1)/2$ and $z\ge0$. At such a state put
\[
F(v,z)=v+\left\lceil\sqrt{4z+2v(v-1)}\right\rceil .
\]
The shortest successful trip required to visit altitude at most $-b$, for an arbitrary positive integer $b$, takes exactly
\[
F(v,z+b)+\lceil2\sqrt b\rceil
\]
moves. Here a prescribed-depth trip is a finite sequence of legal moves ending at $(0,0)$; it may visit $(0,0)$ earlier, as permitted by the registered `Reach` relation. The ordinary shortest landing automatically stops at the first visit. For $v<0$, viability implies $4z+2v(v-1)≥4v^2$, so the separate minimum horizon $|v|$ is already included in $F$. In particular **every** optimal landing from a viable state stays above or on the surface. Any trajectory going below zero takes at least two more moves than an optimal safe one. The additive lower bound two is attained, for instance from $(v,z)=(0,3)$, where $F(0,3)=F(0,4)=4$.

Here is the argument for the prescribed-depth formula. At the first crossing below or onto $-b$ the velocity is negative. Before finishing, the velocity must reach zero. Until its first return to zero the altitude can only decrease. Therefore the flight stops at some altitude $-D$ with $D\ge b$. Translation and reflection show that the two legs require at least $F(v,z+D)$ and $F(0,D)$ moves. Both are nondecreasing in $D$, and concatenating shortest legs at $D=b$ gives equality. In Lean, `depth_iff` states the sharp result at every exact integer horizon, by specifying the inequalities for the two leg lengths.

For completeness the Lean proof also constructs a safe route of every possible duration. Write $h$ for the number of remaining moves. Every successful trajectory satisfies $|v|\le h$ and $4z+2v(v-1)\le(h-v)^2$, by induction on the legal first move. If $v>0$, braking to $v-1$ preserves the bounds. For a downward initial velocity $-d$ choose the largest nonnegative next downward speed $e$ in $\{d-1,d,d+1\}$ satisfying $e\le h-1$ and $e(e+1)\le2z$. The latter condition reserves enough altitude to brake after this step. The choices cover every viable state satisfying the bounds: if $d+1$ fits, the remaining upper bound is the original one after expansion. If altitude prevents the faster choice then $2z\le(d+1)(d+2)-2$, or $2z\le d(d+1)-2$ when only the slower choice fits. These follow because consecutive integers have even product. Substitution gives the next upper bound in each case. If the time limit prevents the faster choice, substitute $h=d$ or $h=d+1$ directly. At $h=0$ the only possible state is the destination. Conversely an approach with initial velocity $-d$ loses at least $d(d-1)/2$ altitude before it can arrest that motion. These arguments give the exact safe time and its equality with unrestricted time at all viable starts.

## The only exceptional neighbors

In the nonnegative quadrant the only neighboring pair whose landing times differ by more than three is $(1,0),(2,1)$. Their times are one and five. This proves Hasler’s 2023 correction. In fact, for any $u\le i+1$ and $w\le j+1$, $T(u,w)>T(i,j)+3$ occurs exactly at the same directed pair.

To see this, set $h=T(i,j)$. The time inequality gives $h\ge2i$ for $i\ge2$, since $2i(i-1)\ge i^2$. The same conclusion holds when $i=0$ or when $i=1$ and $j>0$. Increasing both coordinates by one and the time by three enlarges the slack in the square inequality by $4(h-2i)\ge0$. Decreasing either nonnegative coordinate preserves feasibility at that time. At $(1,0)$ the remaining rectangle has just six points. Only $(2,1)$ needs five moves. The formal theorem uses the registered `T` directly.
