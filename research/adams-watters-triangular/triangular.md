# Irreducible partitions into triangular numbers grow faster than every polynomial

Write $T_j=j(j+1)/2$ for $j\ge0$. Let $a(n)$ count unordered partitions into positive triangular numbers smaller than $n$ such that no selection of two or more parts sums to a triangular number smaller than $n$. Franklin T. Adams-Watters conjectured in 2005 that $a(n)\to\infty$. Uniformly over all integers $n\to\infty$, including triangular values,
$$
\liminf_{n\to\infty}\frac{\log a(n)}{(\log n)^2}\ \ge\ \frac1{20}.
$$
Here and below logarithms are natural. In particular $a(n)$ grows faster than every fixed power of $n$. Off the triangular numbers the same bound holds for his related sequence in which the sum of all the parts is also tested for triangularity. [A109038](https://oeis.org/A109038) · [A109037](https://oeis.org/A109037)

**Exactly four parts.** Let $a_4(n)$ count the admissible partitions with exactly four parts. For every $\varepsilon>0$,
$$
a_4(n)=\frac{\sigma(2n+1)}{24}+O_\varepsilon(n^{1/2+\varepsilon}).
$$
We use two classical representation counts. For ordered nonnegative indices let $r_j(v)$ count the solutions $T_{i_1}+\cdots+T_{i_j}=v$. Legendre's four-triangular-number identity is $r_4(n)=\sigma(2n+1)$. Also $r_2(v)\le4\,\tau(8v+2)$, by the injective map $(i,j)\mapsto(2i+1,2j+1)$ to representations of $8v+2$ by two squares and the two-square divisor formula. Thus $B(n)=\max_{0\le v\le n}r_2(v)=n^{o(1)}$ by the classical divisor bound. [Hirschhorn, Theorems 1 and 5](https://web.maths.unsw.edu.au/~mikeh/webpapers/paper122.pdf) · [Ewell on the two-square and two-triangular counts](https://www.fq.math.ca/Scanned/30-2/ewell.pdf)

A specified zero coordinate leaves at most $O(\sqrt n)B(n)$ possibilities: choose one remaining index, then the final pair. A specified equal pair has the same bound by choosing its common value. If a specified pair sums to a triangular number $t$, there are $O(\sqrt n)$ choices of $t$, then at most $B(n)^2$ representations of $t$ and $n-t$. If a specified triple sums to a triangular number $t$, the pair $(t,n-t)$ consists of two triangular numbers, so there are at most $B(n)$ choices. The triple itself has at most $O(\sqrt n)B(n)$ representations. These are all possible proper forbidden subsets. Outside the union of the listed exceptional sets each unordered partition has exactly $4!$ orderings; tuples with equal parts affect the count by at most the same error. At triangular $n$, the full four-term sum is permitted by definition. This proves the four-part estimate, which already settles the conjecture.

**A growing number of parts.** Set $m=\lfloor(\log n)/10\rfloor$ and take $n$ large enough that $m\ge5$. Write $u=\sqrt{n/m}$ and $d=m-4$. Choose each of the first $d$ indices from $0$ through $\lfloor u/2\rfloor$. For $u\ge2$ each triangular number chosen is at most $u^2/2$, so the residual sum is at least $n/2$. Legendre's identity gives at least $n$ ordered four-part completions for each initial choice. Thus the total number of ordered $m$-tuples is at least $n(u/2)^d$.

For $s=d$ or $d+1$, the number of nonnegative index vectors with $\sum_{i=1}^s T_{j_i}\le n$ is at most
$$
\binom{\lfloor\sqrt{2sn}\rfloor+s}{s}\le (7\sqrt{n/s})^s\le e^2(7u)^s .
$$
Indeed $\sum_i j_i^2\le2n$, then Cauchy–Schwarz bounds $\sum_i j_i$, and stars and bars counts all vectors below that bound. The binomial estimate follows from $\binom{M}{s}\le(eM/s)^s$, and $(m/s)^{s/2}\le e^{(m-s)/2}$.

A specified zero coordinate leaves $m-3=d+1$ free coordinates and a final pair with at most $B(n)$ choices. For a specified subset of size $j$, $2\le j\le m-2$, whose sum is triangular, choose that triangular sum in $O(\sqrt n)$ ways. Reserve two positions on each side, choose the remaining $d$ free coordinates with total at most $n$, then fill the two pairs in at most $B(n)^2$ ways. For $j=m-1$ the triangular subset sum and the complementary triangular part can be chosen in at most $B(n)$ ways. Inside that subset reserve two positions, leaving $d+1$ free coordinates and at most $B(n)$ choices for the final pair. There are at most $2^m$ subset choices; the choices of the reserved positions are fixed for each subset.

Dividing the resulting union bound by $n(u/2)^d$, the fraction of bad tuples is at most
$$
O\!\left(n^{-1/2}m\,28^m B(n)^2\right)=o(1).
$$
For the terms with $d+1$ free coordinates use $u\le\sqrt n$. The convergence follows from $\log(28)/10<1/2$. Every remaining tuple is positive and has no proper triangular subsum of size at least two. Passing to unordered partitions loses a factor of at most $m!$. Therefore
$$
\log a(n)\ge \log n+(m-4)\log(u/2)-\log(m!)+o(1)
=\left(\tfrac1{20}+o(1)\right)(\log n)^2
$$
as a lower bound. The argument uses the classical triangular representation counts and a uniform estimate for the cost of the forbidden subsums.
