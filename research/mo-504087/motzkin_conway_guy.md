# The first missing Motzkin weight is the Conway–Guy difference

Ven Popov's [MathOverflow question 504087](https://mathoverflow.net/questions/504087) asks whether his greedy construction always gives the first differences of the Conway–Guy sequence. The answer is yes. Popov announced on 21 November 2025 that he thought he had proved the correspondence. The argument below was derived independently. It uses the distinct-subset-sums theorem of [Bohman, 1996, Theorem 1](https://doi.org/10.1090/S0002-9939-96-03653-2).

Write $T_k=k(k+1)/2$ and set $c_0=0$. For $i\ge1$ let $c_i=k$ when $T_{k-1}<i\le T_k$. Then $c_i=\lfloor\sqrt{2i}+1/2\rfloor$, since $2T_{k-1}<(k-1/2)^2<2(T_{k-1}+1)$ and $2T_k<(k+1/2)^2$. Write $w_i=u_i-u_{i-1}$, where $u_i$ is the Conway–Guy sequence. Telescoping its recurrence gives
$$
w_1=1,\qquad w_{i+1}=\sum_{j=i-c_i+1}^{i}w_j. \tag{1}
$$
In particular $w_2=1$ and the $w_i$ are positive and nondecreasing.

## A set of paths whose weights fill an interval

Consider integer heights $h_0=0,h_1,\ldots,h_i=h$ with consecutive heights differing by at most one and $0\le h_j\le c_j$. Give the path weight $\sum_{j=1}^i h_j w_j$. For $0\le h\le c_i$ its smallest and largest possible weights are
$$
 L_i(h)=\sum_{j=1}^i (h+j-i)_+ w_j,\qquad
 U_i(h)=\sum_{j=1}^i \min(c_j,h+i-j)w_j. \tag{2}
$$
The Lipschitz condition and cap force these pointwise bounds. Both bounding profiles are feasible paths. For the lower one, $c_i-c_j\le i-j$ ensures the cap at $j$. For the upper one, the minimum of two 1-Lipschitz functions is 1-Lipschitz, and $c_0=0$ fixes the start. Thus (2) gives attained endpoints. Set $L_0(0)=U_0(0)=0$.

First compute the upper endpoint for paths returning to zero:
$$
 U_i(0)+1=w_{i+1}\qquad(i\ge0). \tag{3}
$$
For $i=0,1$ this is immediate. For $i\ge2$ set $k=c_i\ge2$. Subtracting (2) at $i-1$ from (2) at $i$ shows that $U_i(0)-U_{i-1}(0)$ is the sum of $w_j$ over $1\le j<i$ with $j+c_j\ge i$. These are precisely $i-k+1\le j<i$. Indeed $T_{k-2}\le i-k\le T_{k-1}$ and $T_{k-2}+1\le i-k+1$, so $c_{i-k}\le k-1$ and $c_{i-k+1}\ge k-1$. The endpoint $i-k=0$ is allowed. Monotonicity of $j+c_j$ now gives the claimed range, whose weight is $w_{i+1}-w_i$ by (1). This proves (3).

We next show that consecutive endpoint intervals touch or overlap on the integer line:
$$
 U_i(h)+1\ge L_i(h+1)\qquad(0\le h<c_i). \tag{4}
$$
For fixed $i\ge1$, the difference on the two sides is concave in the real variable $h$, since each minimum defining $U$ is concave and each positive part defining $L$ is convex. It suffices to check $h=0$ and $h=c_i-1$. At $h=0$, (3) gives $w_{i+1}\ge w_i=L_i(1)$.

For the top endpoint put $V_i=\sum_{j=1}^i c_jw_j$ and $G_i=V_i-w_i+1-L_i(c_i)$. Since $c_j\le c_i$ for $j<i$, we have $U_i(c_i-1)=V_i-w_i$. We prove that $G_i$ is zero at each block start and nonnegative throughout. At $i=1$ it is zero. In a block $a=T_{k-1}+1\le i\le b=T_k$, at every $a\le i<b$ equation (2) gives
$$
 L_{i+1}(k)-L_i(k)=k w_{i+1}-\sum_{j=i-k+1}^i w_j
                    =k w_{i+1}-w_{i+1}.
$$
Consequently $G_{i+1}-G_i=w_i$. At the block boundary,
$$
 L_{b+1}(k+1)-L_b(k)=(k+1)w_{b+1},
 \qquad G_{b+1}-G_b=w_b-w_{b+1}.
$$
The block has exactly $k$ members, so (1) gives $w_{b+1}=\sum_{j=a}^b w_j$. The net change from $G_a$ to $G_{b+1}$ is therefore zero, proving (4).

Now induct on $i$ to show that every integer in $[L_i(h),U_i(h)]$ is a path weight. The assertion holds at $i=0$. When extending a path to height $h$, the allowed predecessor heights form the nonempty interval
$$
 \max(0,h-1)\le t\le \min(c_{i-1},h+1).
$$
They contribute all integers in $[L_{i-1}(t),U_{i-1}(t)]+hw_i$ by induction. Both endpoints are nondecreasing in $t$, and consecutive intervals have no integer gap by (4). Their union is an integer interval. Its endpoints are (2), as the extremizing paths exist. This proves the assertion for every $i,h$.

## The greedy rule

At stage $n>2$ take $i=n-1$ and $h=0$. The interval result and (3) give every integer from $0$ to $w_n-1$ as a weight of a capped Motzkin path. A positive weight uses a nonflat path, and the final height is zero, so each such positive weight belongs to Popov’s forbidden set at stage $n$.

To exclude $w_n$ even among the uncapped paths, suppose such a representation existed. Append a height $s_n=-1$ to the profile $s_0=0,\ldots,s_{n-1}=0$. Then $\sum_{j=1}^n s_j w_j=0$, and $e_j=s_j-s_{j-1}$ lies in $\{-1,0,1\}$ with $e_n=-1$. Summation by parts gives
$$
 0=\sum_{j=1}^n e_j (u_n-u_{j-1}).
$$
The positive and negative coefficients select different subsets of the $n$ distinct integers $u_n-u_0,\ldots,u_n-u_{n-1}$. This contradicts Bohman's theorem. Thus $w_n$ is exactly the least missing positive weight. Since $w_1=w_2=1$, induction identifies the greedy and Conway–Guy difference sequences at every index.

The source also asks about arbitrary difference vectors. The universal obstruction implication is stronger and fails. A counterexample is supplied directly by the source's vector $(3,1,1,2)$: at stage three the only nonzero forbidden weight is $3$, and at stage four the forbidden weights are $1,3,4$. Neither stage selects a forbidden value. The associated integers $(7,4,3,2)$ satisfy $7=4+3$, with full signed height vector $(1,0,-1,-1)$. The claim about the standard initial values stands independently of that stronger implication.
