# A basis of order three at exponent 1.55

For $c=31/20$, put $F(n)=\lfloor n^c\rfloor$ for integers $n\ge0$. Every nonnegative integer is a sum of three values of $F$. The minimum order is exactly three, since the only values through 11 are $0,1,2,5,8$ and no two sum to 11. This gives an exponent strictly above $3/2$ for the order-three case of David S. Newman's varying-exponent question. [Original question](https://mathoverflow.net/q/191547)

### A walk centered at a half-integer slope

Write $f(x)=x^c$, $\gamma=2-c=9/20$, $\beta=(c-1)/c=11/31$, and $T=10^{12}$. Suppose first $N\ge10^{20}$ and put $x=(N/2)^{1/c}$. Choose $s\le x$ so that $f'(s)$ is the largest half-integer of the form $m+1/2$ with $m$ integral and $m+1/2\le f'(x)$. Set $v=\lfloor s\rfloor$. In particular $0\le f'(x)-f'(s)<1$.

We have $x>2T$, since $2(2T)^c<10^{20}$. On $[T+1,2T]$, $f''(z)=(341/400)z^{-\gamma}\ge(341/800)T^{-\gamma}$, giving $f'(2T)-f'(T+1)>1$. Thus $s>T+1$ and $v\ge T$. On $[0.99v,1.01v]$ we have

$$0.84v^{-\gamma}\le f''(z)\le0.87v^{-\gamma}.$$

These rational bounds follow from $0<\gamma<1$ by bounding $(v/z)^\gamma$ between $100/101$ and $100/99$. In particular $f'(1.01v)-f'(v+1)\ge0.84v^{-\gamma}(0.01v-1)>1$, so $x<1.01v$.

Set $t=v^\gamma$ and $D=\lfloor0.55t\rfloor$. Then $D\ge0.54t$, $D+1\le0.56t$, and $[v-D,v+D]\subset [0.99v,1.01v]$. On this interval $|f'(z)-f'(s)|\le0.87(D+1)/t<1/2$. Consequently for each unit subinterval the increment of the floor $F$ is one of the consecutive integers $m,m+1$. For the integer walk

$$W(d)=F(v+d)+F(v-d),\qquad 0\le d\le D,$$

this gives $W(d+1)-W(d)\le1$. The second derivative bound and Taylor's theorem applied at $v$ give

$$W(D)-W(0)\ge(0.84/t)D^2-2\ge0.24t.$$

Here the subtraction of two accounts for both floors. The last inequality uses $t\ge(10^{12})^{9/20}$. By first crossing, every integer between $2F(v)$ and $2F(v)+0.24t$ is a pair sum.

### Using the third term

Put $R=N-2F(v)\ge0$. Since $f'(z)/f''(z)=z/(c-1)$,

$$f(x)-f(s)\le\frac{x}{c-1}\big(f'(x)-f'(s)\big)\le\frac{20x}{11}.$$

Also $f(s)-f(v)\le f'(v+1)\le2v^{11/20}$. It follows that

$$R<40x/11+4v^{11/20}+2<5v.$$

Choose the largest $w$ with $F(w)\le R$. Since $w^c<R+1\le5v$, we have $w+1\le3v^{20/31}$, using $5^{20/31}<2.9$ and $v\ge T$. By the mean-value theorem and the floor error,

$$R-F(w)<F(w+1)-F(w)\le c(w+1)^{c-1}+1\le3v^\beta.$$

For the last bound, $3^{11/20}<1.9$. Now $\gamma-\beta=59/620$ and $T^{59/620}>12.5$, so $3v^\beta\le0.24t$. The pair interval therefore supplies $N-F(w)$.

### The finite bridge

The accompanying exact computation checks that every integer in $[100000,22100000]$ is a sum of two $F$-values and that every integer in $[0,99999]$ is a sum of three. It determines $F(j)$ by comparing integer twentieth powers with $j^{31}$. Shifting a bit set by each listed value marks sums with an explicit integer summand. [Finite verifier](newman_31_20.py)

For $100000\le N<10^{20}$ take the largest $w$ with $F(w)\le N-100000$. Then $w+1\le10^{13}$ because $F(10^{13})\ge10^{20}$. On $[0,10^{13}]$ the derivative is bounded by $(31/20)10^{143/20}<22000000$, an integer upper bound for each difference of floors. Hence $100000\le N-F(w)<22100000$, which lies in the verified pair interval. This completes the proof. $\square$

### The varying exponent

For every fixed $1<c<(1+\sqrt5)/2$, three truncated $c$-th powers represent every sufficiently large integer. The threshold can be chosen uniformly on each compact interval $J$ inside this range.

Indeed, define $f,x,s,v$ as before and let $N$ tend to infinity. Then $v\to\infty$ uniformly for $c\in J$, since $x=(N/2)^{1/c}$ tends uniformly to infinity and $f'(s)>f'(x)-1$. For $z\in[v/2,2v]$, there are constants $0<a<b$ depending only on $J$ such that

$$av^{c-2}\le f''(z)=c(c-1)z^{c-2}\le bv^{c-2}.$$

This lower bound gives $f'(2v)-f'(v+1)>1$ for all sufficiently large $v$, uniformly on $J$. Thus $x<2v$. Take $D=\lfloor v^{2-c}/(4b)\rfloor$. The band $[v-D,v+D]$ lies in $[v/2,2v]$, and throughout the band $|f'(z)-f'(s)|\le bv^{c-2}(D+1)<1/2$. The symmetric walk again has upward steps at most one. Its endpoint gain is at least $av^{c-2}D^2-2$, which exceeds $K v^{2-c}$ for some $K>0$ depending only on $J$ and for all sufficiently large $v$.

The identity $f'/f''=z/(c-1)$ gives $N-2F(v)=O_J(v)$ as in the fixed-exponent proof, where $F(n)=\lfloor n^c\rfloor$. Removing the largest available third term leaves a remainder $O_J(v^{(c-1)/c})$ above $2F(v)$ by the derivative bound for consecutive terms. The exponent difference $2-c-(c-1)/c$ is strictly positive on $J$, and its minimum there is positive. The pair interval absorbs that entire remainder.

In particular, there is an $\varepsilon>0$ such that the minimum order is exactly three for every $31/20\le c\le31/20+\varepsilon$. Take a compact interval inside the above range with left endpoint $31/20$. It supplies a common large-target threshold. Below it, choose a representation at $31/20$ for each target. The floor of $j^c$ is constant on a sufficiently short right neighborhood of $31/20$ for each of the finitely many arguments used. Shrink that neighborhood further so that the terms through 11 are still $0,1,2,5,8$; the absence of a pair sum for 11 then proves the lower bound on the order.

For $c<3/2$, Konyagin's binary theorem already gives representation of all sufficiently large integers by two terms. The result at $3/2$ for every integer has a separate short proof. These arguments give lower bounds on the possible exponents in Newman's further question; the largest exponent remains undetermined. [Konyagin](https://doi.org/10.1023/A:1023279809491) · [Three-halves proof](https://github.com/Mapika/open-math-agents/tree/5ce93b3972c63b26ca68a98d63ec9adf52f1eaa2/research/mo-191547)
