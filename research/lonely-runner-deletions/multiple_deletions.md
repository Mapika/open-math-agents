# Exact lonely-runner gaps after multiple speed deletions

**STATUS: PARTIAL.** Given a nonempty finite set of positive integer speeds $V$, put
$L(V)=\max_t\min_{v\in V}\|vt\|$, where the norm is distance to the nearest integer.
Write $[M]=\{1,\ldots,M\}$. Let $D$ be any nonempty set of deleted speeds with
$M\ge2\max D$, and set $V=[M]\setminus D$. For each $q\in D$ define

$$
h_q=\min\{h\ge1:hq\notin D\},\qquad
C_q(M)=\min\{c\ge M+(h_q-1)q+1:\gcd(c,q)=1\}.
$$

Then the exact answer is

$$
L(V)=\max_{q\in D}\frac{h_q}{C_q(M)}. \tag{1}
$$

Thus arbitrary deletions in this range attain precisely the largest of the values obtained by deleting one of the initial multiple strings $q,2q,\ldots,(h_q-1)q$. The comparison also covers speed 1. It gives a strict Lonely Runner bound $L(V)>1/(|V|+1)$ except for $M=2,D=\{1\}$. For fixed $D$, beyond an explicit threshold, $L(V)=H/(M+c(M))$ with $H=\max h_q$ and an explicitly computable periodic function $c$. A second formula below covers deletions anywhere in $[M]$.

The string case of (1) is a known result of Liu. Zhang used rational neighborhoods around missing speeds to study single replacements, following earlier work of Goddyn and Wong. Davis gives the full single-deletion formula. The extra assertion of (1) is the exact maximum over all the strings in an arbitrary missing set. The strict lower bound can also be deduced from the known string case by monotonicity and the comparison at the end of this note. [Liu, Theorem 18](https://www.calstatela.edu/sites/default/files/surveyrevisionnew.pdf) · [Goddyn and Wong](https://www.sfu.ca/~goddyn/Papers/063tight_lonely_runner.pdf) · [Zhang, §2](https://arxiv.org/html/2608.13599v3) · [Davis, single-deletion proof](https://itsdavis.com/solved-conjectures/results/zhang-deletion-values/proof/).

### Rational neighborhoods for arbitrary missing sets

For any $M\ge1$ and any proper $D\subset[M]$, set $T=1/(M+1)$.
Use $q\in D$ and reduced $0\le a<q$, including $a=0$ for $q=1$.
For $v\in V$ write $r_v$ for the least nonnegative residue of $av$ modulo $q$. Define

$$
i=\min r_v,\quad u=\min\{v:r_v=i\},\qquad
j=\min(q-r_v),\quad w=\max\{v:q-r_v=j\}.
$$

Let $x_*$ be $(j-i)/(u+w)$ truncated to $[0,T]$ and put

$$
W(q,a)=q^{-1}\min(i+ux_*,j-wx_*).
$$

For every nonempty $V=[M]\setminus D$, $L(V)$ is the maximum of $T$ and all the $W(q,a)$. On the window $t=(a+x)/q$, $0\le x\le T$, we have $0\le vx<1$. Thus the two distances from $r_v+vx$ to its surrounding multiples of $q$ are $r_v+vx$ and $q-r_v-vx$. An intercept greater by at least one can never minimize either family on the window. The least distance over all speeds, multiplied by $q$, therefore equals $\min(i+ux,j-wx)$. Its maximum is the displayed $W$ after dividing by $q$.

Conversely, at every real $t$, two of the $M+1$ fractional parts $0,t,\ldots,Mt$ have circular distance at most $T$, by their circular gaps. Hence $|bt-c|\le T$ for some $1\le b\le M$ and integer $c$. Reduce $c/b$ to $a/q$ so that $|qt-a|\le T$. If all retained speeds have distance greater than $T$, then $q\in D$. Reflection $t\mapsto-t$ and reduction modulo one let us use the positive side of one of the listed windows. Finally $t=1/(M+1)$ gives distance at least $T$ for every retained speed. These arguments include empty $D$ and establish the all-range formula.

### Evaluation when all holes lie in the lower half

Fix $q\in D$ and put $h=h_q$. The integer $hq$ is at most $\max D+q\le M$, so the least speed of residue zero is $u=hq$. All of the last $q$ speeds $M-q+1,\ldots,M$ are retained. For $q>1$, $j=1$ and $w$ is the unique integer in that final interval for which $aw\equiv-1\pmod q$. For $q=1$ we also have $j=1$ and $w=M$. As $a$ varies, $w$ runs through exactly the numbers coprime to $q$ in that interval. The intersection occurs at $x=1/(hq+w)\le T$. Its value is $h/(hq+w)$. The smallest possible denominator is $C_q(M)$. It is at most $M+hq$, and $h(M+1)>M+hq$ since $h\ge2$ and $q\le M/2$. Each of these window optima exceeds $T$, proving (1).

### Consequences

Put $k=|D|$ and $q=\min D$. We have $k-1+q\le \max D\le M/2$. Writing $h=h_q$ gives
$h(M-k+1)\ge M+hq\ge C_q(M)$.
Equality throughout requires $h=2$, $M=2\max D$, and $D=[q,\max D]\cap\mathbb Z$. If $q\ge3$, any $q$ consecutive integers contain at least two residues prime to $q$, so the first coprime is strictly below $M+hq$. For $q=2$ the latter endpoint is even. Finally if $q=1$ then $h=\max D+1$, forcing $M=2$ in the equality case. That example gives the single speed 2 and value $1/2$.

Fix $D$ and let $B=\max D$, $H=\max_{q\in D}h_q$. Then $1\le C_q(M)-M\le h_q q\le 2B$ since $(h_q-1)q\in D$. If $M>2B(H-1)$, a term with numerator $H$ is at least $H/(M+2B)>(H-1)/M$. Consequently

$$
L([M]\setminus D)=\frac{H}{M+c(M)},\qquad
c(M)=\min_{h_q=H}(C_q(M)-M).
$$

Each offset is periodic in $M$ modulo $q$. A period for $c$ is the least common multiple of the $q$ with $h_q=H$. In particular $M L([M]\setminus D)\longrightarrow H$. For example, $D=\{2,3,4,6\}$ has longest initial string $2,4,6$. For $M>36$, the exact value is $4/(M+7)$ when $M$ is even and $4/(M+8)$ when $M$ is odd.

The companion checker compares both formulas with a direct search over rational breakpoints. On a nonconstant linear piece of the distance to an integer the slope is $v$ or $-v$. At any positive local maximum of the lower envelope an ascending and a descending branch meet, possibly from the same speed. Their intersection has denominator dividing $u+v$. This proves completeness of the independent search.
