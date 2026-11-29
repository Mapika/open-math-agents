# Greedy cube averages through an explicit range

For the greedy sequence in [Derek Orr’s A245621](https://oeis.org/A245621), the proposed odd and even formulas hold through index $2\cdot10^{100000}+1$. Colin Barker's step-two recurrence consequently holds throughout its stated range up to that index. The [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/36215) reports checking the formulas directly for the first thousand terms.

Write $f(x)=7x^3-9x^2+5x-1$. Jacklarmer identified the running sums and the obstruction $f(x)=y^3$ in a [research board note](https://lefttosolve.com/api/desk/board?problem=oeis-a245621). The continued-fraction exclusion below gives the larger certified range. We first give the greedy argument, then certify that no such solution has $x\le10^{100000}$.

## Greedy choices

The sequence begins at zero. Suppose the proposed terms have been taken through index $2x-1$, so its current sum is $(2x-1)(x-1)^3$. The proposed earlier pairs and this sum follow inductively from the following calculation. At index $2x$, an average of $(x-1)^3$ requires the last, already used term $(x-1)^3$. Any smaller average yields a negative candidate when $x\ge2$: with $r=x-1\ge1$, $2x(r^3-(r-1)^3)>r^3$, since $r^3-(r-1)^3\ge r^2$ and $2x>r$. At $x=1$ there is no smaller average. The next cube average is $x^3$, which requires the term $2x\cdot x^3-(2x-1)(x-1)^3=f(x)$. It exceeds $x^3$ and strictly exceeds every earlier even term: $f(x+1)-f(x)=21x^2+3x+3>0$. Thus this is the least available choice and leaves sum $2x\cdot x^3$.

At index $2x+1$ a repeated average $x^3$ requires the term $x^3$. Every smaller average gives a negative candidate by the same difference bound. None of the earlier odd terms is $x^3$. If $f(j)$ is not a cube for $1\le j\le x$, none of the earlier even terms equals it either. Thus this choice is available and the sum becomes $(2x+1)x^3$. The two formulas are cubic polynomials on their separate parities, so their fourth differences vanish.

## A finite list of rational approximants

Put $X=7x-3$, $Y=y$ and $\alpha=\sqrt[3]{49}$. Then $f(x)=y^3$ implies
$$X^3+8X+2=49Y^3.$$
Here $X\ge4$, $Y>0$ and $(X,Y)=1$. Any common prime would divide 2, but even $X,Y$ contradict the equation modulo 8. Since $X<\alpha Y$, we have
$$
0<Y^2(\alpha-X/Y)
=\frac{(8X+2)Y}{X^2+\alpha XY+\alpha^2Y^2}
\le\frac{8+2/X}{3\alpha}<1.
$$
Also $Y<2x$ since $f(x)<8x^3$.

For clarity, here is why only three fractions per continued-fraction step need testing. Let $p_i/q_i$ be the convergents of $\alpha$ and choose the last $i$ with $q_i\le Y$. For $Y=1$ use the same rule, including the two initial denominator-one convergents when present. Write $a$ for the next partial quotient, $\theta\in(a,a+1)$ for the next complete quotient, and $\beta=q_{i-1}/q_i$. If $X/Y$ differs from $p_i/q_i$, then
$$
|Xq_i-Yp_i|<q_i/Y+Y/q_{i+1}<2,
$$
so the determinant has absolute value one. Consecutive convergents form a unimodular basis. Hence $(X,Y)=k(p_i,q_i)\pm(p_{i-1},q_{i-1})$. The minus case lies on the opposite side of $p_i/q_i$ from $\alpha$, and has $Y^2|X/Y-\alpha|>Y/q_i\ge1$. In the plus case $1\le k<a$ apart from a preceding convergent when denominators coincide. Its normalized error is
$$
\frac{(k+\beta)(\theta-k)}{\theta+\beta}.
$$
When $2\le k\le a-2$, both factors in the numerator are at least two, so their product is at least their sum $\theta+\beta$. That leaves $k=1,a-1$ and the convergent $k=a$. The principal convergents, including the initial integer, are tested by this rule.

[The exact certificate](check_cf.py) takes a decimal exponent as argument. It encloses $\alpha$ between adjacent rationals with denominator $10^{200016}$ for the stated bound. It computes their common partial quotients by Euclidean divisions and aborts if an unresolved quotient appears before the denominator bound. Every fraction satisfying $X\equiv4\pmod7$ and $4\le X$, $1\le Y\le 2\cdot10^{100000}$ in the list is tested by exact modular arithmetic, followed when necessary by integer equality. The run examined 193,465 common partial quotients and 56,615 candidates, with no positive solution. This is a finite verification. The all-index conjecture still requires controlling arbitrarily large solutions.
