# Convergence at every fixed depth by rescaling

Fix an integer $d\ge2$. Let $A(1)=A(2)=1$ and, writing $A^d$ for the $d$-fold iterate, let
$$
A(n)=A(A^d(n-1))+A(n-A^d(n-1))\qquad(n\ge3).
$$
Then $A(n)/n\to\alpha$, where $\alpha$ is the unique positive root of $\alpha+\alpha^d=1$.

Isgur and Rahman proved slow growth and identified the only possible limit. Benoît Cloitre proved a rigidity lemma for two commuting, complementary maps and a scaling theorem for a class of recurrences that includes the lag-two Mallows–Conway sequence. We apply his lemma to the $d$-fold iterate of a limit profile and its complement. The compactness argument follows the proof of Cloitre’s Theorem 3. That theorem assumes a bounded distance between one discrete branch and the sequence value. The argument below obtains the requisite commutation directly from the fixed-depth recurrence. Cloitre, Ma and Zhang independently proved the depth-two limit and a sharp error estimate there using Pascal words. [Isgur–Rahman, Proposition 1 and Theorem 2.1](https://doi.org/10.37236/583) · [Cloitre, *On the Mallows–Conway sequence*, §3, Lemmas 1–2 and Theorem 3](https://oeis.org/A005229/a005229.pdf) · [Cloitre–Ma–Zhang, §10 and Appendix A](https://arxiv.org/html/2611.15815v1)

## Limits along anchor scales

Put $g_j=j+1$ for $0\le j<d$ and $g_j=g_{j-1}+g_{j-d}$ thereafter. Isgur and Rahman give $A(g_j)=g_{j-1}$ for $j\ge1$ and $A(n+1)-A(n)\in\{0,1\}$. The anchor ratios satisfy $g_{j+1}/g_j\to r=1/\alpha$, as follows also from the primitive companion matrix of the recurrence, whose directed graph contains a loop and a cycle through all $d$ vertices.

Set $A(0)=0$, let $\widetilde A$ be the piecewise linear interpolation through its values at the nonnegative integers, and take any sequence of scales $s=g_{j_i}\to\infty$. The functions $F_s(x)=\widetilde A(sx)/s$ on $[0,\infty)$ are nondecreasing and 1-Lipschitz, with $0\le F_s(x)\le x$. By Arzelà–Ascoli on compact intervals and diagonal extraction, a subsequence converges locally uniformly to a function $f$ with these properties. For each fixed $k\in\mathbb Z$, along the same subsequence $g_{j_i+k}/s\to r^k$ and $A(g_{j_i+k})/s\to r^{k-1}$. Thus $f(r^k)=r^{k-1}$ for all integers $k$.

Fix $x>0$ and take $n=\lfloor sx\rfloor$. Whenever nonnegative integers $t_s$ satisfy $t_s/s\to y$, one has $A(t_s)/s=F_s(t_s/s)\to f(y)$ by local uniform convergence and the Lipschitz bound. Starting with $t_s=n-1$ and applying this observation $d$ times gives $A^d(n-1)/s\to f^d(x)$. Applying it to both branches of the discrete recurrence now yields
$$
f(x)=f(f^d(x))+f(x-f^d(x)).
$$
The equation at zero follows from $f(0)=0$.

## The iterate and its complement

Write $H=f^d$ and $G=\mathrm{id}-H$. Both are nonnegative and nondecreasing because $0\le f(x)\le x$ and $H$ is nondecreasing and 1-Lipschitz. The profile equation gives
$$
 f\circ G=f-f\circ H=f-H\circ f=G\circ f.
$$
Consequently $H$ and $G$ commute. They sum to the identity, and the geometric anchors give $H(r^k)=r^{k-d}$ and $G(r^k)=r^k-r^{k-d}=r^{k-1}$ for all $k\in\mathbb Z$.

These are the hypotheses of Cloitre’s Lemma 2 with parameters $(d,1)$. For completeness, fix $x>0$ and take $r^k\le x\le r^{k+1}$. Put $z_{a,b}=r^{da+b}H^aG^b(x)$ for $a,b\ge0$. Applying the monotone iterates to the two anchors gives $r^k\le z_{a,b}\le r^{k+1}$. Commutation and $H+G=\mathrm{id}$ give
$$
 z_{a,b}=p z_{a+1,b}+(1-p)z_{a,b+1},\qquad p=r^{-d},\quad 1-p=r^{-1}.
$$
Cloitre’s Lemma 1 makes such a bounded array constant. Indeed, expanding the two neighboring entries $t$ times puts both averages on the same diagonal with coefficients from the $\mathrm{Binomial}(t,p)$ law shifted by one relative to each other. By unimodality the sum of absolute differences of these two coefficient sequences equals twice the maximal atom, which tends to zero by Stirling’s formula for fixed $0<p<1$. Boundedness thus gives $z_{a+1,b}=z_{a,b+1}=z_{a,b}$. Taking the two neighbors of $(0,0)$ gives $H(x)=\alpha^d x$ and $G(x)=\alpha x$, also valid at zero.

Since $f$ commutes with $G(x)=\alpha x$, it commutes with multiplication by $1/\alpha$ as well. The nondecreasing map $u(x)=f(x)/\alpha$ therefore satisfies $u^d(x)=\alpha^{-d}f^d(x)=x$. If $u(x)>x$, monotonicity gives $u^d(x)\ge u(x)>x$. The reversed inequalities rule out $u(x)<x$. Thus $f(x)=\alpha x$.

Finally, if convergence failed, some integers $n_i\to\infty$ would have $|A(n_i)/n_i-\alpha|$ bounded away from zero. Choose $s_i=g_{j_i}\le n_i<g_{j_i+1}$ and pass to a subsequence on which $n_i/s_i\to x\in[1,r]$ and $F_{s_i}$ converges locally uniformly. We have shown its limit is $f(x)=\alpha x$. Hence $A(n_i)/n_i=F_{s_i}(n_i/s_i)/(n_i/s_i)\to\alpha$, a contradiction.
