# How many even powers can occur in Boyd's numerator?

Let `a ≥ 3` be an integer. Let E be a finite set of distinct positive even integers, possibly empty. Write

$$F(x)=a+x-\sum_{e\in E}x^e,\qquad D(x)=1+x-xF(x).$$

If the floor sequence starting at $u_0=a$, $u_1=a^2-a+1$, $u_{n+2}=\lfloor u_{n+1}^2/u_n\rfloor$ has generating function $F/D$, then **$|E|=a-1$**. Its reduced denominator then has degree $\max E\ge 2(a-1)$.

Boyd observed the common factor $1+x$ in particular examples. This argument proves its necessity throughout this family of candidate numerators. It gives a condition on an exact representation. [Boyd's annotated chapter, pp. 7–8](https://www.researchgate.net/publication/262181133_Linear_recurrence_relations_for_some_generalized_Pisot_sequences_-_annotated_with_corrections_and_additions) · [Boyd's 2016 example](https://oeis.org/A275904)

## Growth of the floor sequence

Put $q_n=u_{n+1}/u_n$. Since the seeds satisfy $u_1\ge(a-1)u_0$, induction using the integral lower bound $(a-1)u_{n+1}$ gives $q_n\ge a-1\ge2$. The floor rule gives $0\le q_n-q_{n+1}<1/u_{n+1}$. Thus $q_n$ decreases to a limit $L\ge2$. Summing the rounding errors and using doubling gives
$$0\le q_n-L\le 2/u_{n+1},\qquad 0\le b_n:=u_{n+1}-Lu_n\le 1.$$
Summing $b_j/L^{j+1}$ shows that $u_n/L^n$ tends to a finite $C\ge u_0>0$ and $0\le CL^n-u_n\le1/(L-1)$. Consequently $U(x)=\sum u_n x^n$ has precisely one pole in the open unit disk, at $1/L$, with the rest of $U(x)-C/(1-Lx)$ analytic there. Also $B(x)=\sum b_nx^n=((1-Lx)U(x)-u_0)/x$ has nonnegative coefficients. For rational $U$ this transformation preserves every nonzero pole other than $1/L$.

## Counting the exponents

Write $k=|E|$. Any common zero of $F,D$ must be $-1$ since $D+xF=1+x$. If $k\ne a-1$, then $F(-1)=a-1-k\ne0$ and there is no cancellation. For $x>0$ set
$$H(x)=D(x)/x=x^{-1}-x-(a-1)+\sum_{e\in E}x^e.$$

If $k>a-1$, then $H(1)>0$ and $H(x)\to+\infty$ as $x\downarrow0$, while $H(1/2)\le 3/2-(a-1)+1/3<0$. The bound $1/3$ sums all positive even powers of $1/2$. This gives two distinct genuine poles in the open disk, a contradiction.

If $1\le k<a-1$, then $H(1)<0$ and $H(x)\to+\infty$ as $x\to+\infty$. Let $R>1$ be its first root beyond 1. Extending the same Laurent polynomial to negative arguments gives $H(-1)=H(1)<0$ and $H(-R)=H(R)+2(R-R^{-1})>0$. Thus $U$ has a pole at some $-r$ with $1<r<R$. Its transformed series $B$ has finite radius at most $r$. There is no positive pole at or below $r$ after cancellation of $1/L$, since the unique positive pole below 1 is removed, $D(1)\ne0$, and $R$ is the first positive pole beyond 1. This contradicts Pringsheim's theorem on power series with nonnegative coefficients. If $k=0$, $D=1-(a-1)x-x^2$ has one negative and just one positive root. The same argument applies after cancellation of the unique positive pole.

Hence $k=a-1$. In this case $F(-1)=D(-1)=0$ and the greatest common divisor is precisely $1+x$ up to a nonzero constant because it divides $D+xF$. The degree of $D$ is $1+\max E$. Cancelling leaves degree $\max E$, which is at least $2k$ since the exponents are distinct positive even integers.
