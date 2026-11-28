# Ehrhart positivity for every generalized snake poset

**Theorem.** Every coefficient of the Ehrhart polynomial of the order polytope of a generalized snake poset is strictly positive, from its constant term through its leading term. This proves Conjecture 5.2 of Lee, Vindas-Meléndez and Wang. We use their maximal-subladder recurrence (Theorem 4.14) and the Narayana formula for a ladder (Theorem 4.9). Braun and Jal also use the Jacobi-polynomial identification of the Narayana polynomial, in their proof of $h^*$-real-rootedness. [Lee, Vindas-Meléndez and Wang](https://arxiv.org/abs/2411.18695) · [Braun and Jal](https://arxiv.org/abs/2607.00922)

## A change of variable

Write $h_w(z)$ for the Ehrhart numerator of the snake word $w$ of length $n-1$. Its degree is $n$, and the order polytope has dimension $d=2n+2$. The initial diamond has $n=1$. Define
$$
F_w(v)=\left(\frac{v+1}{2}\right)^n h_w\left(\frac{v-1}{v+1}\right).
$$
The right hand side is a polynomial, including at $v=-1$. For any polynomial $F$, say it has nonnegative Fourier coefficients if its Laurent expansion after $v=(y+y^{-1})/2$ has nonnegative coefficients. Sums and products preserve this property.

Let $J_m$ denote the transform of the ladder numerator of degree $m$, extending to $J_0=1$. Then $J_1=v$. By the Narayana formula and the explicit binomial expansion for the Jacobi polynomial, $J_m=P_m^{(1,1)}(v)/(m+1)=2C_m^{(3/2)}(v)/((m+1)(m+2))$, where $C_m^{(3/2)}$ is the Gegenbauer polynomial. Indeed the numerator in the original variable is $\sum_{i=0}^m\binom{m+1}{i}\binom{m+1}{i+1}z^i/(m+1)$. The generating function $(1-2vt+t^2)^{-3/2}$ for the Gegenbauer polynomials becomes $(1-yt)^{-3/2}(1-y^{-1}t)^{-3/2}$. Consequently, for $a,b\ge0$, $a+b=m$, the coefficient of $y^{a-b}$ in $J_m((y+y^{-1})/2)$ is
$$
c_m(a,b)=\frac{2u_au_b}{(m+1)(m+2)},\qquad u_i=\frac{(3/2)_i}{i!},
\tag{1}
$$
where $(3/2)_i$ is a rising factorial. Frequencies outside this row have coefficient zero.

## Three nonnegative Fourier expansions

Besides $J_m$, the following two polynomials have nonnegative Fourier coefficients wherever they are defined:
$$
U_m=J_m-\tfrac12 vJ_{m-1}\quad(m\ge1),\qquad
V_m=J_m-vJ_{m-1}+\tfrac14v^2J_{m-2}\quad(m\ge2).
\tag{2}
$$

Here are explicit sign checks. Write $r(x)=2x/(2x+1)$ and $s(x)=4x(x-1)/((2x+1)(2x-1))$. On nonnegative integers these are the ratios $u_{x-1}/u_x$ and $u_{x-2}/u_x$ with missing entries zero. Since multiplication by $v$ averages adjacent frequencies, the coefficient of $U_m$ at $y^{a-b}$ divided by $c_m(a,b)$ is
$$
1-\frac{m+2}{4m}(r(a)+r(b))
=\frac{4ab(a+b)+2(a^2+b^2)+(a-b)^2}{2(a+b)(2a+1)(2b+1)}\ge0.
$$
For $V_m$ the corresponding ratio is
$$
K=1-\frac{m+2}{2m}(r(a)+r(b))+
\frac{(m+1)(m+2)}{16m(m-1)}\bigl(s(a)+2r(a)r(b)+s(b)\bigr).
\tag{3}
$$
If $a=0$ or $b=0$, put $M=m-2\ge0$. It simplifies to $3(3M^2+9M+8)/(4(2M+3)(2M+5))$. Otherwise put $A=a-1$, $B=b-1$, $S=A+B$ and $T=AB$. Multiplying (3) by the positive denominator $4m(m-1)(2a-1)(2a+1)(2b-1)(2b+1)$ and collecting terms gives
$$
15S^4+30S^3+45S^2+30S+
(40S^3+60S^2+156S+112)T+16(S^2-S+4)T^2 .
$$
All terms are nonnegative, including at $a=b=1$. This proves (2).

## Appending a maximal run

For a nonempty word $A$, write $A'$ for the prefix with its last letter removed; the prefix of a one-letter word is the initial diamond. We use induction on the number of maximal constant runs to show that $F_w$, $F_{w'}$ and $F_w-\tfrac12vF_{w'}$ all have nonnegative Fourier coefficients. For a single run these are $J_m,J_{m-1},U_m$. The diamond itself has transform $v$.

Suppose $w$ is formed by appending a run of $m-1\ge1$ letters to $A$, with its first letter different from the last letter of $A$. Set $P=F_A$, $Q=F_{A'}$. The source recurrence, with the change of variable above and the matching degrees of its summands, reads
$$
F_w=QJ_m+PJ_{m-1}-vQJ_{m-1}.
\tag{4}
$$
For $m>2$ the same formula with $m-1$ in place of $m$ gives $F_{w'}$. For $m=2$ that formula gives $QJ_1+PJ_0-vQJ_0=P$, also the correct value. Rearranging (4) yields
$$
\begin{aligned}
F_w &= Q U_m+(P-\tfrac12vQ)J_{m-1},\\
F_{w'} &= Q U_{m-1}+(P-\tfrac12vQ)J_{m-2},\\
F_w-\tfrac12vF_{w'} &= Q V_m+(P-\tfrac12vQ)U_{m-1}.
\end{aligned}
$$
Every factor on these right hand sides has nonnegative Fourier coefficients by (1), (2) and the induction hypothesis. This proves the assertion for every word.

## Returning to the ordinary Ehrhart coefficients

The Laurent polynomial from $F_w$ is symmetric under $y\mapsto y^{-1}$. Thus
$$
F_w(v)=\sum_{j=0}^n \alpha_j T_j(v),\qquad \alpha_j\ge0,
$$
where $T_j((y+y^{-1})/2)=(y^j+y^{-j})/2$ is the Chebyshev polynomial. The top coefficient $\alpha_n$ is positive because the leading coefficient of $F_w(v)$ is $2^{-n}h_w(1)>0$. Substitution $v=(1+z)/(1-z)$ gives
$$
h_w(z)=\sum_{j=0}^n \alpha_j(1-z)^{n-j}
\sum_{i=0}^j {2j\choose 2i}z^i. \tag{5}
$$
Indeed the two Laurent terms for $T_j$ become the expansions of $(1+\sqrt z)^{2j}$ and $(1-\sqrt z)^{2j}$ after multiplication by $(1-z)^j$.

Divide (5) by $(1-z)^{d+1}$, the denominator of the Ehrhart series. For a fixed $j$, put $D=d-n+j=n+j+2$ and $p=D+1-2j=n+3-j>0$. The contribution before its factor $\alpha_j$ has coefficient at $z^x$ equal to
$$
[w^{2x}]\frac{1}{(1-w)^{2j+p}(1+w)^p}.
\tag{6}
$$
To see this, extracting the even coefficients of $(1-w)^{-2j}(1-w^2)^{-p}$ gives the numerator $\sum_i\binom{2j}{2i}z^i$ over $(1-z)^{2j+p}$. This includes $j=0$.

The rational function in (6) is proper and has poles only at $w=1,-1$. All its partial-fraction coefficients in powers of $(1-w)^{-1}$ and $(1+w)^{-1}$ are positive. At $w=1$ they are the first $2j+p$ Taylor coefficients of $(2-u)^{-p}$ with $u=1-w$. At $w=-1$ they are the first $p$ coefficients of $(2-u)^{-(2j+p)}$ with $u=1+w$. For each pole order $a\ge1$, the coefficient of $w^{2x}$ in either $(1-w)^{-a}$ or $(1+w)^{-a}$ is $\binom{2x+a-1}{a-1}$, which has positive ordinary coefficients through degree $a-1$. The largest pole order is $2j+p=D+1$, so (6) is a polynomial in $x$ with positive coefficients through degree $D$. Summing these polynomials with nonnegative weights in (5) gives nonnegative Ehrhart coefficients. The term $j=n$ has positive weight and $D=d$, proving strict positivity in every degree.

[Exact verification of the Fourier identities and small words](generalized_snake_fourier.py)
