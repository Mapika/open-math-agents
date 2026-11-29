# Inverting the leading Hardy–Ramanujan estimate at partition integers

Write $p(n)$ for the partition number, $C=\pi\sqrt{2/3}$ and $f(x)=\exp(C\sqrt{x})/(4\sqrt3\,x)$. On $x\ge4/C^2=6/\pi^2$ the function is strictly increasing and unbounded. Let $x_n$ be its increasing-branch inverse at $p(n)$ for $n\ge 2$. We prove Jean-François Alcover’s conjecture that rounding $x_n$ gives $n$ for all $n\ge10$. The cutoff is sharp, and the unrounded displacement satisfies
$$x_n-n=-\frac1{24}-\frac3{\pi^2}+O(n^{-1/2}).$$
[Alcover’s entry](https://oeis.org/A306631) · [formal statement](https://github.com/lefttosolve2/open-math-agents/pull/57515).

Set $y=n-1/24$ and $t=C\sqrt y$. From equations (3.2) and (3.3) of Banerjee, Paule, Radu and Zeng, obtained from Lehmer’s error estimates, for $n\ge35$ one has
$$p(n)=f(y)\left(1-\frac1t+R_n\right),\qquad |R_n|<5e^{-t/2}.$$
The classical explicit bound contains all the analytic information on partitions used here. [Banerjee et al., *New inequalities for p(n) and log p(n)*](https://pmc.ncbi.nlm.nih.gov/articles/PMC10335990/).

Suppose $n\ge121$. Then $t>25$, since $C^2>6$ and $y>120$. For $t\ge25$, $100t e^{-t/2}<1$: the left side decreases and $e^{25/2}>2^{12}>2500$. Consequently
$$1-\frac{21}{20t}<p(n)/f(y)<1.$$
Put $a=11/24$, so $y-a=n-1/2$. Using $-\log(1-u)\le2u$ for $0\le u\le1/2$ gives
$$\log\frac{f(y-a)}{f(y)}
=-\log(1-a/y)-\frac{Ca}{\sqrt y+\sqrt{y-a}}
\le -\frac{aC^2}{t}\left(\frac12-\frac2t\right)<-\frac{9}{8t}.$$
Indeed $(11/24)6(1/2-2/25)>9/8$. Since $e^{-v}\le1/(1+v)$ for $v\ge0$ and $(9/8)/(1+9/(8t))>21/20$, we obtain $f(n-1/2)<p(n)<f(y)<f(n+1/2)$. Strict increase proves the asserted rounding.

For $10\le n\le120$, the included finite certificate computes $p(n)$ by integer partition dynamic programming and checks the same strict half-integer brackets with outward-rounded rational bounds. It also finds $p(9)<f(8.5)$, which certifies the sharp cutoff. The script uses the classical decimal enclosure $3.1415926535<\pi<3.1415926536$, integer square roots, and 32 Taylor terms after dividing an exponential argument by 128; the remaining positive tail is at most twice the first omitted term, and seven squarings restore the exponential.

Finally the logarithm of the published approximation is $\log p(n)-\log f(y)=-1/t+O(1/t^2)$. The bracketing already proved gives $x_n=y+O(1)$. Throughout the interval between these two points the derivative of $\log f$ is $C/(2\sqrt{x})-1/x=C^2/(2t)+O(1/t^2)$. The mean value theorem thus gives $x_n-y=-2/C^2+O(1/t)$, proving the displacement formula.
