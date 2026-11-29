# A transition law for the number of cyclic valleys

Let $T(n,k)$ count permutations of $n$ distinct labels whose circular word has exactly $k$ strict local minima. For $n=m+1$ and $1\le k\le\lfloor n/2\rfloor$, put
$$
 R_{m,k}=\frac{T(n,k)}{n\,2^{n-2k}k^{n-1}},\qquad t_{m,k}=m e^{-m/k}.
$$
Uniformly over all feasible columns as $m\to\infty$,
$$
 R_{m,k}=\exp(-2t_{m,k})+o(1).
$$
In particular the fixed-column equivalent conjectured by Václav Kotěšovec holds along a moving column **if and only if** $m/k-\log m\to+\infty$. On the scale $m/k-\log m\to c\in\mathbb R$, the ratio instead tends to $\exp(-2e^{-c})$. Above that range, when $m/k-\log m\to-\infty$, it tends to zero. The error in the full-range formula is absolute.

A more precise estimate holds for each fixed $L>0$. Uniformly when $t_{m,k}\le L$,
$$
 R_{m,k}=\exp(-(2m+4-2k)e^{-m/k})
              +O_L\!\left(\frac{(\log m)^2}{m}\right).
$$
The factor $2m+4-2k$ retains a correction of order $1/\log m$ inside the transition.

## Exact enumeration and earlier work

Cut the circular word at its smallest label, erase that label and read the remaining $m$ letters. The erased label contributes one valley, neither endpoint of the remaining word can be a valley, and interior valleys become interior peaks on complementing the labels. There are $n$ choices of the original position of the minimum. This is Andrew Howroyd's relation $T(n,k)=nP(m,k-1)$, where $P(m,h)$ counts linear permutations with $h$ interior peaks. This also holds at $n=2$ with one cyclic valley. [Kotěšovec's conjecture and Howroyd's formula](https://oeis.org/A263789) · [Interior peak numbers](https://oeis.org/A008303)

Write $P_m(u)=\sum_h P(m,h)u^h$ and $A_m(z)=\sum_{\pi}z^{\mathrm{des}(\pi)}$. Stembridge's enriched-partition identity (Remark 4.8), together with Euler's polynomial identity, gives
$$
 P_m\!\left(\frac{4z}{(1+z)^2}\right)
 =\frac{2^{m-1}}{(1+z)^{m-1}}A_m(z),\qquad
 A_m(z)=(1-z)^{m+1}\sum_{j\ge1}j^m z^{j-1}.
$$
Désiré André already derived the recurrence and an exact fixed-column expansion for circular sequences into polynomial multiples of $(2j)^n$, with polynomial degrees $k-j$ for $1\le j\le k$ (§§60 and 104). [André, 1895](https://doi.org/10.24033/bsmf.519)

Both polynomial identities are classical. In particular the registered fixed-$k$ conjecture is already a corollary of the peak-polynomial transform. Canfield and Wilf obtained an exact expansion and uniform subcritical asymptotics for the number of alternating runs of linear permutations. Here the statistic is cyclic valleys, and the question is the finite transition factor when the fixed-column approximation ceases to hold. [Stembridge identity and normalization](https://doi.org/10.1016/j.aam.2023.102591) · [Canfield and Wilf](https://doi.org/10.1016/j.jcta.2007.05.006)

Set $x=z/(1+z)^2$. For any formal power series $G$,
$$
 [x^h]G(z(x))=[z^h](1-z)(1+z)^{2h-1}G(z),
$$
by formal residue substitution, including $h=0$. In the peak identity take $h=k-1$. Writing
$$
 A=m+2,\qquad B=m+2-2k,\qquad
 F(z)=(1+z)^A(1-z)^{-B}=\sum_{\ell\ge0}d_\ell z^\ell,
$$
one obtains the exact formula
$$
 R_{m,k}=\sum_{\ell=0}^{k-1}(-1)^\ell d_\ell(1-\ell/k)^m.
$$
Feasibility implies $B\ge1$, so $d_\ell\ge0$.

## A quantitative estimate

Set $q=e^{-m/k}$. For $0\le\ell<k/2$, use $0\le-\log(1-x)-x\le x^2$ for $0\le x\le1/2$ and $1-e^{-u}\le u$ to get
$$
 0\le q^\ell-(1-\ell/k)^m\le (m\ell^2/k^2)\,q^\ell.
$$
For $\ell\ge k/2$ interpret the second term as zero if $\ell\ge k$. The same bound with factor 4 holds, since $4m\ell^2/k^2\ge1$. Thus
$$
 |R_{m,k}-F(-q)|\le \frac{4m}{k^2}(q\,d/dq)^2F(q).
$$
For $mq\le L$ and large $m$, $q\le1/2$, $A+B\le 2m+4$, $F(q)\le\exp(O(mq))$, and $|(\log F)'(q)|+|(\log F)''(q)|=O(m)$. Hence the derivative term on the right is $O_L(1)$. Also $\log F(-q)=-(A+B)q+O(mq^2)$. If $m/k\le2\log m$, these estimates prove the quantitative assertion. Otherwise $q<m^{-2}$, and the exact sum gives $|R_{m,k}-1|\le F(q)-1=O(1/m)$; the proposed exponential also differs from one by $O(1/m)$.

When $mq\to t\in(0,\infty)$, one has $k/m\to0$, so the estimate gives $R_{m,k}\to e^{-2t}$. The same conclusion at $t=0$ follows directly from $F(q)-1=O(mq)$.

## Passing through the rest of the range

For fixed $k$, the ratios $R_{m,k}$ are nondecreasing in $m$ on their feasible range. To see this, insert a new largest label in a linear permutation of length $m$ with $k-1$ interior peaks. The two slots adjacent to each old peak preserve the number of peaks, as do the two end slots. All $2k$ slots are distinct. The inserted label can be deleted uniquely, so $P(m+1,k-1)\ge2k\,P(m,k-1)$. The denominator $2^{m-1}4^{1-k}k^m$ for the linear count gains exactly the same factor.

Suppose now $t_{m,k}\to\infty$. In particular $k\to\infty$. Fix $L>0$. For all large $m$, increase the integer $m$, keeping $k$ fixed, to the least $M\ge m$ for which $M e^{-M/k}\le L$. This exists since the function tends to zero. At the crossing,
$$
 L e^{-1/k}\le M e^{-M/k}\le L
$$
by comparison with $M-1$. Monotonicity and the finite-window estimate give $\limsup R_{m,k}\le e^{-2L}$. Letting $L\to\infty$ proves the assertion. Applying these three cases to subsequences in the compactified interval $0\le t\le\infty$ yields uniform absolute-error convergence and the stated sharp criterion.
