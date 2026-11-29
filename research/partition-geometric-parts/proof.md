# Powers of a fixed base in an ordinary partition

Let $E_b(n)$ be the expected number of parts in $\{b,b^2,b^3,\ldots\}$ in a uniformly chosen partition of $n$, counting multiplicity, where $b$ is a fixed integer at least two. Put $t=\pi/\sqrt{6n}$ and $v=\log_b(1/t)$. We obtain

$$
E_b(n)=\frac{1}{(b-1)t}-\frac{v}{2}+\Phi_b(v)+\frac{3}{(b-1)\pi^2}+o(1).
$$

The continuous period-one function $\Phi_b$ is given below by two convergent series. For $b=2$, the leading term gives Václav Kotesovec’s 2016 asymptotic for the total number of positive-power-of-two parts, after multiplication by the partition number $p(n)$. The leading equivalence is also a specialization of Grabner, Knopfmacher and Wagner’s Theorem 2. Their section 3 gives a fixed-size correction for the number of distinct parts. Here we determine the order-one term for geometric sets of part sizes. [OEIS A073119](https://oeis.org/A073119) · [Grabner, Knopfmacher and Wagner](https://www.finanz.math.tugraz.at/~wagner/PartitionStatistics.pdf)

## Reduction to the Boltzmann mean

Set $D(j)=\#\{k\ge1:b^k\mid j\}$. Removing $r$ copies of a prescribed part $b^k$ gives a bijection from partitions containing at least $r$ such copies to partitions of $n-rb^k$. Summing these tail probabilities gives the following convolution, recorded for $b=2$ by Alcover. [OEIS A073119, program section](https://oeis.org/A073119/internal)

$$
E_b(n)=\sum_{j=1}^n D(j)\,\frac{p(n-j)}{p(n)}.
$$

The partial sums satisfy

$$
\sum_{j\le x}D(j)
 =\sum_{k\ge1}\left\lfloor\frac{x}{b^k}\right\rfloor
 =\frac{x}{b-1}+O_b(\log(2+x)).
$$

The measure assigning mass $tD(j)$ at $tj$ therefore converges on bounded intervals to Lebesgue measure divided by $b-1$. Its mass on $[0,x]$ is at most $x/(b-1)$, uniformly in $t$. Partial summation controls the exponential tail. Hence for each nonnegative integer $r$,

$$
t^{r+1}\sum_{j\ge1} D(j)j^r e^{-tj}\ \longrightarrow\ \frac{r!}{b-1}.
$$

Write $c=2\pi/\sqrt{6}$, so $t=c/(2\sqrt n)$. The Hardy–Ramanujan expansion gives $p(m)=e^{c\sqrt m}(4\sqrt{3}\,m)^{-1}(1+d/\sqrt m+O(m^{-1}))$ for a constant $d$. Its explicit value cancels in the ratio. [Hardy and Ramanujan](https://www.imsc.res.in/~rao/ramanujan/collectedpapers/combinatory/images/paper36.pdf)

Put $x=tj$. Uniformly for $j\le\sqrt n(\log n)^2$, expansion of $\sqrt{n-j}$, the prefactor $n/(n-j)$ and the ratio of the parenthetical factors gives

$$
\frac{p(n-j)}{p(n)}
 =e^{-x}\left(1+\frac{j}{n}-\frac{tj^2}{4n}
   +O\!\left(\frac{1+x^4}{n}\right)\right).
$$

The remainder after the quadratic term in the exponent is $O(x^3/n)$. The square of the retained quadratic term is $O(x^4/n)$, the prefactor remainder is $O(x^2/n)$, and the parenthetical ratio is $1+O((1+x)/n)$. All corrections to the exponent tend uniformly to zero on this range. For $\sqrt n(\log n)^2<j\le n/2$, concavity of the square root and the bounded prefactor give $p(n-j)/p(n)=O(e^{-tj})$. For $n/2<j\le n$, monotonicity and the partition estimate at $\lfloor n/2\rfloor$ bound the ratio by $O(n\exp(-c(1-1/\sqrt 2)\sqrt n))$. The partial-sum bound on $D$ makes both tails negligible after multiplication by any fixed power of $n$. The summed Taylor error is $O_b(1/(nt))=o(1)$ by the moment bounds.

Expanding a geometric series gives $\sum_{j\ge1}D(j)e^{-tj}=F_b(t)$, where

$$
F_b(t)=\sum_{k\ge1}\frac{1}{\exp(tb^k)-1}.
$$

Applying the moment limits with $r=1,2$, the two correction sums equal $1/((b-1)nt^2)+o(1)$ and $-1/(2(b-1)nt^2)+o(1)$. Since $nt^2=\pi^2/6$, we have proved

$$
E_b(n)-F_b(t)\ \longrightarrow\ \frac{3}{(b-1)\pi^2}.
$$

## The periodic term

Define $u(x)=1/(\exp(x)-1)-1/x$. Near zero $u(x)=-1/2+O(x)$, and at infinity $u(x)=O(1/x)$. For $0\le\theta\le1$ set

$$
\Phi_b(\theta)=\frac{\theta}{2}
  +\sum_{j\le0}\left(u(b^{j-\theta})+\frac12\right)
  +\sum_{j\ge1}u(b^{j-\theta}).
$$

Both sums converge uniformly. Reindexing gives $\Phi_b(1)=\Phi_b(0)$, so the periodic extension is continuous. Put $L=\lfloor v\rfloor$ and $\theta=v-L$. Subtract $1/(tb^k)$ from each summand of $F_b(t)$ and write $j=k-L$. There are $L$ terms with $j\le0$ when $t$ is small. Extending the centered series down to minus infinity costs $O_b(t)$ by the estimate near zero. Thus $F_b(t)=1/((b-1)t)-v/2+\Phi_b(\theta)+O_b(t)$, as required. This reindexing is a special case of the analysis of dyadic harmonic sums. [Flajolet, Gourdon and Dumas](https://algo.inria.fr/flajolet/Publications/mellin-harm.pdf)

For $b=2$ this yields $E_2(n)=\sqrt{6n}/\pi-(\log_2 n)/4+O(1)$. Multiplying by $p(n)\sim e^{\pi\sqrt{2n/3}}/(4\sqrt{3}\,n)$ gives both equivalences in the registered statement. [Statement PR 15371](https://github.com/lefttosolve2/open-math-agents/pull/15371)
