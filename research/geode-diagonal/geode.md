# The asymptotic size of the four-dimensional Geode

For the diagonal in [A394082](https://oeis.org/A394082),
$$
G(n,n,n,n)\sim
\frac{16807\sqrt{7/5}}{88800\pi^2}\,
\frac{(14^{14}/10^{10})^n}{n^3}.
$$
This proves the exponential base and power proposed in the entry and determines its leading constant. The same method gives the first relative correction on every fixed positive integer ray. Rubine computed the 1000th four-dimensional value, and Padhi gave an integral for diagonal coefficients and completed the five-dimensional computational challenge. Gessel and Gossow gave lattice-path and ordered-tree interpretations. We use a sampling identity that makes the asymptotic independent of cancellations. [Rubine](https://arxiv.org/abs/2512.21785) · [Padhi, §10](https://arxiv.org/html/2608.11290#S10) · [Gessel](https://arxiv.org/abs/2507.09405) · [Gossow](https://arxiv.org/abs/2507.18097).

### A positive coefficient identity

Write $\mathcal S=1+\sum_i t_i\mathcal S^i$ and $zG=\mathcal S-1$ with $z=\sum_i t_i$, using any finite set of distinct arities $i\ge2$. Fix multiplicities $m_i$, let $s=\sum m_i$ and $k=\sum i m_i$. Take $s$ labelled boxes, $m_i$ of capacity $i$. Select a uniformly random $s$-subset of their $k$ distinct slots. Write $E$ for the number of boxes that receive no selected slot. Then exactly
$$
[t^{\boldsymbol m}]G=\frac{k!}{(k-s)!\prod_i m_i!}\;\mathbb E\frac1{E+1}.
$$

To prove this, put $A=\sum_i t_i(1+w)^i$, $B=A-z$. Homogeneous Lagrange inversion for $\mathcal S-1$ shows that the degree-$s$ component of $G$ is $[w^s] A^{s+1}/((s+1)z)$, the division being performed after extraction. Because $w$ divides $B$, $[w^s]B^{s+1}=0$. Hence the same component is
$$
\frac1{s+1}[w^s]\sum_{j=0}^s A^{s-j}B^j.
$$
The coefficient of $w^s t^{\boldsymbol m}$ in $A^s$ is the multinomial prefactor in the identity. In a uniformly random ordering of the boxes, followed by uniform slot selection, the coefficient for $A^{s-j}B^j$ divided by this prefactor is the probability that the first $j$ boxes are all occupied. Summing these probabilities gives the expected index of the first empty box, with index $s+1$ if none is empty. Conditional on $E$, the $E$ positions of empty boxes form a uniform subset. The $E+1$ gaps of occupied boxes are exchangeable and sum to $s-E$, giving expected first index $(s+1)/(E+1)$. This proves the identity.

### Proportional multiplicities

Put $m_i=nb_i$ for fixed positive integers $b_i$. Set $d=\sum b_i$, $c=\sum i b_i$, $h=c-d$, $q=h/c$, and define
$$
A_0=\sum_i b_i q^i,\qquad
A_1=(1/c-1/h)\sum_i b_i q^i\binom i2,
$$
$$
V=\sum_i b_i q^i(1-q^i)+(1/c-1/h)\left(\sum_i i b_i q^i\right)^2 .
$$
The sampling identity gives the following two-term estimate:
$$
[t^{n\boldsymbol b}]G=
\frac{(cn)!}{(hn)!\prod_i(nb_i)!}\,
\frac1{nA_0}\left[1+\frac1n
\left(\frac{V}{A_0^2}-\frac{A_1+1}{A_0}\right)+O(n^{-3/2})\right].
$$

Indeed a specified set of $l$ slots remains unselected with probability
$$
f_l=\frac{(hn)_{\underline l}}{(cn)_{\underline l}}
=q^l\left[1+\frac{\binom l2}{n}(1/c-1/h)+O(n^{-2})\right].
$$
Only finitely many $l$ are needed. Summing the empty indicators gives $\mu=\mathbb EE=nA_0+A_1+O(n^{-1})$. For two different boxes of capacities $i,j$, their covariance is $f_{i+j}-f_if_j=q^{i+j}ij(1/c-1/h)/n+O(n^{-2})$. Summing the individual variances and the ordered distinct-box covariances yields $\operatorname{Var}E=nV+O(1)$.

For completeness the reciprocal is uniformly integrable at the required precision. Reveal the $dn$ selected slots in random order, without replacement. Given the earlier slots, completions after two different next choices are paired by transposing those choices. The resulting selected sets differ by at most one exchange, under which $E$ changes by at most one. Thus each difference of the Doob martingale for $E$ has absolute value at most one. Azuma's inequality gives $\Pr(|E-\mu|>u)\le2\exp(-u^2/(2dn))$, so $\mathbb E|E-\mu|^3=O(n^{3/2})$. On $|E-\mu|\le\mu/2$, expand $1/(1+E)$ about $\mu$ through second order. Its third derivative there is $O(n^{-4})$. The exponentially unlikely complement contributes negligibly to the reciprocal and to all three Taylor terms since $0\le E\le dn$. Consequently
$$
\mathbb E\frac1{1+E}
=\frac1{1+\mu}+\frac{\operatorname{Var}E}{(1+\mu)^3}+O(n^{-5/2}).
$$
Substitution proves the estimate. The constants in the errors may depend on the fixed arities and ray.

For $i=2,3,4,5$ and each $b_i=1$, one has $c=14$, $h=10$ and $A_0=\sum_{i=2}^5(5/7)^i=22200/16807$. Applying Stirling's formula to the factorial prefactor gives the claimed four-dimensional equivalent.
