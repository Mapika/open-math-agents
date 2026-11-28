# Every nonnegative integer is a sum of three truncated three-halves powers

Write $F(n)=\lfloor n^{3/2}\rfloor$ for $n\ge0$. David S. Newman asked in 2014 whether every nonnegative integer is a sum of three values of $F$, allowing repetitions. We prove that it is. Three is best possible. The values through 17 are $0,1,2,5,8,11,14$, and no two of them sum to 17. [Original question](https://mathoverflow.net/q/191547)

Earlier results address related representation counts. Balanzario, Garaev and Zuazua obtained an almost-all binary result with one prime argument. Iosevich, Langowski, Mirek and Szarek proved a ternary asymptotic formula for equal exponents $1<c<9/8$. The proof below uses elementary estimates and a finite integer calculation. [Balanzario–Garaev–Zuazua](https://doi.org/10.1007/s10474-006-0516-8) · [Iosevich–Langowski–Mirek–Szarek](https://arxiv.org/abs/2106.12015)

## An interval of sums of two terms

Let $u\ge24001$ be odd, $t=\lfloor u/12\rfloor$, and $v=u^2$. We claim that every integer from $2u^3$ through $2u^3+2t$ has the form

$$W(d)=F(v+d)+F(v-d),\qquad 0\le d\le6t.$$

Put $f(x)=x^{3/2}$ and $I=[v-6t,v+6t]$. Throughout $I$,

$$\frac{3u-1}{2}\le f'(x)=\frac32\sqrt{x}\le\frac{3u+1}{2}.$$

Indeed $54t\le6u-1$, so both bounds follow by squaring. The endpoints are consecutive integers. By the mean-value theorem, each difference $F(j+1)-F(j)$ for $[j,j+1]\subset I$ equals one of those two integers. Thus $W(d+1)-W(d)\le1$ for each $d<6t$.

At the center, $W(0)=2u^3$. To bound the other endpoint, observe that $t\ge2000$ and $u+2\le12t+13\le25t/2$. Hence $u^2+6t\le(13t)^2$ and

$$f''(x)=\frac{3}{4\sqrt{x}}\ge\frac{3}{52t}\qquad(x\in I).$$

Taylor's theorem with this lower bound gives

$$f(v\pm6t)\ge u^3\pm9ut+\frac{3(6t)^2}{104t}\ge u^3\pm9ut+t.$$

The final expressions are integers, so the same inequalities hold after taking floors. Adding gives $W(6t)\ge2u^3+2t$. An integer walk with upward steps at most one must visit every integer between its initial and final values. This proves the claim.

## Reaching every target

We use one elementary gap bound. If $R<T^3$ for integers $R\ge0$ and $T\ge1$, choose the largest $c$ with $F(c)\le R$. Since $F(T^2)=T^3$, we have $c+1\le T^2$. On $[c,c+1]$ the derivative of $f$ is at most $3T/2\le2T$. Taking floors and using that $2T$ is integral gives

$$0\le R-F(c)<F(c+1)-F(c)\le2T.$$

First suppose $N\ge2\cdot24001^3$. Choose the largest odd $u$ with $2u^3\le N$, and set $R=N-2u^3$. With $t$ as above, the mean-value theorem for $2x^3$ gives

$$R<2((u+2)^3-u^3)\le12(u+2)^2\le1875t^2<t^3.$$

The gap bound with $T=t$ puts $N-F(c)$ in the interval of pair sums just proved. This supplies all three summands.

For the remaining range we use two finite facts. Every integer in $[1600,63600]$ is a sum of two $F$-values, and every integer in $[0,1599]$ is a sum of three. The accompanying verifier lists the values $F(j)=\operatorname{isqrt}(j^3)$ through 63600 and marks each pair sum up to that bound. It checks every entry of the first interval, then checks every target in the second by subtracting a listed value and looking up the remainder. All operations use integers. [Finite verifier](newman_three_halves.py)

It remains to bridge the finite intervals to the first large target. For $1600\le N<2\cdot24001^3$, apply the gap bound to $R=N-1600$ with $T=31000$, since $31000^3>2\cdot24001^3$. Then $1600\le N-F(c)<63600$, which is a sum of two terms by the finite check. Together the three ranges cover every nonnegative integer. $\square$
