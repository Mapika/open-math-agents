# Dyadic partial sums of Kurkov's two-parameter recurrence

Fix integers $m,k$ and put $b(0)=1$, as in the source's PARI code. For every $n\ge0$ the proposed identity holds:
$$
\sum_{j=0}^{2^n-1} b(j)
=\sum_{i=0}^{n+1}\left\{\begin{matrix}n+1\\i\end{matrix}\right\}
(m-k)^{n+1-i}\prod_{r=0}^{i-1}(1+kr).
$$
Here $b$ is the binary recurrence in [Kurkov's question](https://mathoverflow.net/questions/445990). Braces denote Stirling numbers of the second kind.

Write $[n]=\{0,\ldots,n-1\}$ and identify $S\subseteq[n]$ with the integer whose one-bits occupy $S$. Adding a new highest bit at position $n$ gives the source recurrence
$$
b(S\cup\{n\})=m(n+1-|S|)b(S)+k\sum_{j\in[n]\setminus S}b(S\cup\{j\}).
$$
Indeed, the high bit contributes one to the Hamming weight and zero to the source's sum over zero bits.

In $\mathbb Z[x,y]$ form the polynomial
$$
F_n=\sum_{S\subseteq[n]}b(S)x^{n-|S|}y^{|S|}.
$$
The subsets omitting $n$ contribute $xF_n$ to $F_{n+1}$. For those containing $n$, the first term of the recurrence contributes $my(F_n+x\partial_xF_n)$. In the second term a fixed $T=S\cup\{j\}$ occurs once for each $j\in T$, always with weight $x^{n+1-|T|}y^{|T|}$. Its total contribution over $T$ is $kxy\partial_yF_n$. Thus, with $D=m\partial_x+k\partial_y$,
$$
F_{n+1}=(x+my)F_n+xyDF_n,\qquad F_0=1.
$$

Define $T(P)=xP+xyDP$. The product rule gives $xF_{n+1}=T(xF_n)$, and $T(1)=x$. Therefore $xF_n=T^{n+1}(1)$. Put $c=my-kx$. Since $Dc=0$, the operator $T$ commutes with multiplication by $c$. Its action on monomials is
$$
T(x^i)=(1+ki)x^{i+1}+ic\,x^i.
$$
This formula includes $i=0$. Set $p_i=\prod_{r=0}^{i-1}(1+kr)$, with $p_0=1$. For every $N\ge0$,
$$
T^N(1)=\sum_{i=0}^N\left\{\begin{matrix}N\\i\end{matrix}\right\}p_i c^{N-i}x^i.
$$
At $N=0$ both sides are one. Applying $T$ advances the term with index $i$ to $i+1$ with multiplier $1+ki$, taking $p_i$ to $p_{i+1}$. The other term stays at index $i$ with multiplier $ic$. At each new index the two contributions add by the Stirling recurrence $\{N+1,i\}=\{N,i-1\}+i\{N,i\}$, with missing terms zero.

Set $N=n+1$ and evaluate at $x=y=1$. Then $c=m-k$, and $F_n(1,1)$ sums $b$ over every integer from zero through $2^n-1$. This proves the formula without division, including $m=k$ and zero or negative parameters.

The [existing Lean statement](https://github.com/lefttosolve2/open-math-agents/pull/34318) uses the same powerset encoding. The unweighted specialization $m=k=1$ enumerates the excedance-set sequence [A329369](https://oeis.org/A329369); the [published Lean result about its signed factorial-power transform](https://www.trureturing.org/research/oeis-a329369-conjecture-four/) concerns a different identity. An [integer check](kurkov_dyadic_sums.py) evaluates the source's literal binary recurrence separately from the Stirling sum.

For $k>0$, the closed form itself is the previously known higher-order Eulerian polynomial $k^N A_N^{(1/k)}(m/k)$ at $N=n+1$. Substituting $\alpha=1/k$ and $t=m/k$ into the Stirling formula of Qi and Guo gives exactly the displayed product. The argument above identifies the binary-mask sum with this polynomial and applies directly for every integer $k$. [Qi and Guo, 2017](https://doi.org/10.1016/j.indag.2017.06.010) · [Wang, Dağlı, Liu and Qi, equation (2)](https://doi.org/10.3390/axioms10010037)
