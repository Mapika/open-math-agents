# Nonrecurrence under either upper-rounding convention

Let $u_0=3,u_1=8$ and let the $u_n$ be any positive integers such that
$$0\le u_{n+2}-u_{n+1}^2/u_n\le1$$
for every $n$. Then no nonzero constant-coefficient homogeneous rational recurrence holds from any index onwards. At an integer quotient this allows either the quotient or its successor, independently at each step. The result includes both Boyd's floor-plus-one sequence $S(3,8)$ and Wilson's ordinary ceiling sequence $L(3,8)$. The latter appears in OEIS A048579. [Boyd, p. 338](https://doi.org/10.1093/oso/9780198536680.003.0025) · [Wilson's sequence](https://oeis.org/A048579)

At a nonintegral quotient the upper integer is uniquely determined. For the first 6,000 updates exact division with remainder proves that each quotient is nonintegral. Thus every admissible sequence has the same terms through $u_{6001}$. The checker uses only integer arithmetic. [Prefix verifier](ties.py)

For any continuation let $r_n=u_{n+1}/u_n$, $R=8/3$. The bounds $0\le r_{n+1}-r_n\le1/u_{n+1}$ give $r_n\uparrow q$ with $r_n\le q\le r_n+1/((R-1)u_n)$. In particular $q>R$ by the very first update. The Pisot exclusion applies to the whole closed interval $[u_{6001}/u_{6000},(u_{6001}+1)/u_{6000}]$, which contains every such $q$. [Pisot certificate](../tree/pisot.md)

For the Salem exclusion, the proof for $a=3$ uses $u_n=\lambda q^n+e_n$ with $0\le e_n\le((q-1)(R-1))^{-1}$. This follows by the same telescoping with nonnegative differences. For $g_n=(E-q)^2u_n$, where $E$ denotes forward shift, its lower bound becomes $g_n\ge0$, with $g_n\le1+1/(3(R-1)^2)$ and $\limsup g_n\le1$ as before. These are precisely the closed inequalities used to bound the filter and to force equality of the true orbit with the integral backwards extension. The bounds for $q$ and $\lambda$ used at input 90 still hold inclusively, and depend only on $u_{90}$ and $u_{91}$, common to every continuation. The same integer interval at the sixth backward step is empty. The eventual-recurrence dichotomy between Pisot and Salem requires only the bounded remainder. This exhausts its alternatives. [Salem argument and rational inequalities](../shallit/salem.md)
