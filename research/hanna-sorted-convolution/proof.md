# Hanna’s sorted asymmetric Pascal convolution has no logarithmic factor

Paul D. Hanna forms each new row by convolving the previous ascending row with $(2,1)$ and sorting. Let $a(n)$ denote the largest entry of row $n$, starting from the singleton $[1]$. Then for every $n\ge1$,
$$\frac{3^n}{n+1}\le a(n)\le\frac{36\,3^n}{n}.$$
In particular the ratio of $a(n)$ to Hanna’s conjectured $3^n\log_3(n)/(18n)$ tends to zero. [Original triangle A103286](https://oeis.org/A103286) · [Paul D. Hanna's conjecture A103287, January 2005](https://oeis.org/A103287) · [formal statement](https://github.com/lefttosolve2/open-math-agents/pull/73869)

Divide row $t$ by $3^t$ and list it in decreasing order as $x_{t,0},x_{t,1},\ldots$, appending zeros. Write $M_t=x_{t,0}$. The total mass is one, since the unsorted convolution triples the row sum and sorting preserves it. Consequently $M_t\ge1/(t+1)$ and $x_{t,j}\le1/(j+1)$ for all $j$.

Define $(Tv)_j=(2v_j+v_{j+1})/3$. Applying $T$ to a decreasing row preserves its order. The new decreasing row is obtained by inserting just one number, $M_t/3$, into $Tx_t$ in its sorted position. The other entries of the convolution have exactly the adjacent-average form, including $2x_{t,t}/3$ at the lower end. Thus $M_{t+1}\le M_t$.

Fix a starting time $t$ and put $h=M_t/3$. At every subsequent time the insertion is at most $h$. For $u\ge t$ define the threshold excess $z_{u,j}=\max(x_{u,j}-h,0)$. The positive part of the sorted sequence above the threshold has the same entries in the same positions before and after insertion: every entry strictly above $h$ precedes the inserted value. This remains true at ties because entries equal to $h$ have zero excess. Convexity of the positive part now gives the coordinatewise inequality $z_{u+1}\le Tz_u$. By positivity of $T$ and $z_t\le x_t$, one has
$$M_{t+s}\le h + (T^s x_t)_0
       \le \frac{M_t}{3}+\mathbb E\frac{1}{1+J},\qquad J\sim\operatorname{Bin}(s,1/3).$$
Here the binomial distribution results from expanding the $s$th power of the average of the identity and the one-coordinate shift. Integrating its probability generating polynomial gives
$$\mathbb E\frac1{1+J}=\int_0^1\left(\frac{2+y}{3}\right)^sdy
 =\frac{3}{s+1}\left(1-\left(\frac23\right)^{s+1}\right)\le\frac3{s+1}.$$

For dyadic $d=2^k$ we have $M_d\le18/d$. This holds at $d=1$ since the total mass is one. With $t=s=d$ the preceding bound gives $M_{2d}\le6/d+3/(d+1)\le18/(2d)$. For $d\le n<2d$ monotonicity gives $M_n\le18/d\le36/n$. Combining the two bounds on $M_n$ proves the assertion.

The same argument applies to a fixed positive two-term kernel $(a,b)$ used in the convention $a r_i+b r_{i-1}$. With $p=b/(a+b)$ the threshold is $pM_t$, and the binomial mean of $1/(1+J)$ is at most $1/[p(s+1)]$. To obtain a contraction for every $0<p<1$, choose an integer $k$ with $p(1+1/k)<1$ and use $t=\lfloor kn/(k+1)\rfloor$, $s=n-t$. For all sufficiently large $n$, $np/t$ is bounded by a constant less than one and $n/[p(s+1)]\le(k+1)/p$. Ordinary strong induction gives $M_n=O_p(1/n)$. In particular this also rules out the logarithmic factor recorded in Hanna's symmetric-kernel companion A103285. [A103284](https://oeis.org/A103284) · [A103285](https://oeis.org/A103285)
