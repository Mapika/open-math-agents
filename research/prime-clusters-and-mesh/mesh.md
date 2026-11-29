# Large prime counts and long empty runs on Perry's logarithmic mesh

With $F(t)=t\log t$ and $B_n=\lfloor F(n)\rfloor$, let $A(n)$ count primes in the closed interval $[B_n,B_{n+1}]$, exactly as in Perry's A217864. Then
$$
\limsup_{n\to\infty}\frac{A(n)}{\log\log n}>0.
$$
For every integer $r\ge1$ the sequence also has arbitrarily late runs of $r$ consecutive zeros. These imply both conjectures of the original entry. The entry credits Brauer and Zeitz for infinitely many zeros and Greathouse for deriving unboundedness under Dickson's conjecture. The proofs here transfer unconditional prime clustering and prime gaps to this particular mesh. [Original source](https://oeis.org/A217864) · [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/39395)

**Large counts.** Maynard proved that, for fixed $\epsilon>0$, there are arbitrarily large $x$ for which $[x,x+(\log x)^\epsilon]$ contains $\gg_\epsilon\log\log x$ primes. Take $\epsilon=1/2$. Write $j$ for the index with $B_j\le x<B_{j+1}$. As $x\to\infty$, $x\sim j\log j$, and the mean value theorem gives $B_{j+2}-B_{j+1}=\log j+O(1)\sim\log x$. Two adjacent closed mesh intervals thus cover the cluster. At least one of $A(j),A(j+1)$ is $\gg\log\log x$, even if a prime at the shared endpoint is counted twice. Since $\log\log j\sim\log\log x$, the stated positive limsup follows. [Maynard, Dense clusters of primes in subsets](https://doi.org/10.1112/S0010437X16007296)

**Empty runs.** Westzynthius proved that consecutive prime gaps $(p,q)$ have $(q-p)/\log p$ unbounded. For fixed $r$ take such gaps with $p$ arbitrarily large and $q-p>3(r+1)\log p$. If $j$ is least with $B_j>p$, then $j\sim p/\log p$, and the $r+1$ widths from $B_{j-1}$ through $B_{j+r}$ are each at most $2\log p$ for large $p$. Therefore $p<B_j\le B_{j+r}<q$. This strict containment handles the inclusive, occasionally repeated endpoints and proves $A(j)=\cdots=A(j+r-1)=0$. [Prime-gap theorem and historical references](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p04-p.pdf)
