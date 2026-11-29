# Explicit linear deviations for the first occurrences of signed almost-binary cost

Write $c(m)$ for the fewest summands of the form $\pm(2^j-1)$, $j\ge1$, that sum to $m$. Frank Ruskey asked whether the least positive $a(n)$ with $c(a(n))=n$ satisfies $a(n)=4^n/3+O(1)$. The additive error is unbounded. In fact,
$$
\limsup_{n\to\infty}\frac{|a(n)-4^n/3|}{n}\ \ge\ \frac18 .
$$
[Ruskey, OEIS A192101](https://oeis.org/A192101) · [Cost sequence A192099](https://oeis.org/A192099)

Chandran, Das and Ruskey related the signed cost to the edge-isoperimetric profile of the infinite complete binary tree. Hrubeš and Yehudayoff subsequently stated a logarithmic deficit in the finite tree at the alternating binary numbers $\sigma_d$, and gave the comparison $c(m)-1\le\mathrm{eip}_{T_d}(m)$. At even depth $d=2n-2$, their center is $\sigma_d=(4^n-1)/3$. Thus the cost at these centers falls below $n$ by an unbounded amount. As $|c(x+1)-c(x)|\le1$, their remarks already give a negative answer to the bounded-error question. The unspecified logarithmic constant, together with logarithmic cost for perturbations, gives a power-size excluded interval. Below we give an elementary proof with explicit indices and the linear coefficient $1/8$. [Chandran, Das and Ruskey (2012)](https://arxiv.org/abs/1210.0405) · [Hrubeš and Yehudayoff, ECCC TR15-164](https://eccc.weizmann.ac.il/report/2015/164/) · [ICALP 2016, p. 89:8, remarks after Theorem 5](https://doi.org/10.4230/LIPIcs.ICALP.2016.89)

**An interval of small cost.** Let $T_s=(4^s-1)/3$. For every $s\ge1$, each integer $u$ with $|u|\le R_s=T_s+1-s$ has $c(u)\le s$. For $s=1$ this follows from $R_1=1$. For the induction step, $R_{s+1}=4^s-1+R_s$. Translate the covered interval $[-R_s,R_s]$ by each of
$$
0,\ 1,\ 3,\ 7,\ \ldots,\ 2^{2s}-1.
$$
Each translate costs at most one extra summand. The largest gap between successive centers is $4^s/2$. Since $T_s=4^{s-1}+T_{s-1}$ and $T_{s-1}\ge s-1$, we have $R_s\ge4^{s-1}$. The translated intervals therefore cover every integer from zero through $R_{s+1}$. Negating signs gives the other half. This also yields $c(u)=O(1+\log(1+|u|))$.

**Explicit centers.** For $r\ge3$ take $b_r=2^{2r-1}-1$ and $N=r+b_r-T_r$. Here $N\ge r$, and summation gives
$$
 T_N=b_r+\sum_{j=r}^{N-1}(4^j-1).
$$
Indeed the sum equals $T_N-T_r-(N-r)$, and $N-r=b_r-T_r$. Each term is a permitted summand, so $c(T_N)\le N-r+1$. Combining this representation with the interval of radius $R_{r-2}$ gives
$$
 |m-T_N|\le R_{r-2}\quad\Longrightarrow\quad c(m)\le N-1 .
$$
Consequently $|a(N)-4^N/3|\ge R_{r-2}+1-1/3$. Since $N/4^r\to1/6$ and $R_{r-2}/4^r\to1/48$, we obtain the displayed limsup. The constant is a lower bound.

**Existence of every positive level.** Copies of $1$ represent every nonnegative integer. For a fixed budget $k$, reduce all summands modulo $2^L$. The two choices of sign at each exponent $1,\ldots,L-1$ and the two residues at all exponents at least $L$ give at most $2L$ residues. With zero as padding, sums of at most $k$ terms occupy at most $(2L+1)^k$ residue classes. For large $L$ this is less than $2^L$. Some nonnegative integer has cost greater than $k$. The cost begins at zero and changes by at most one between adjacent integers, so it attains every positive level.

The accompanying Lean proof establishes that for each real $c<1/8$, infinitely many positive indices $n$ satisfy $cn\le |a(n)-4^n/3|$. It obtains the registered disproof by taking $c=1/16$. In the formal construction the same indices are written $N=r+2T_{r-1}$, since $b_r-T_r=2T_{r-1}$.
