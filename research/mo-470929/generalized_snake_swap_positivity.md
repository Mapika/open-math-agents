# Ordinary Ehrhart coefficients under a generalized-snake suffix swap

**Theorem.** At an equal-letter junction, complement every letter from the second of these letters to the end of the word. The Ehrhart polynomial before the swap minus the one after it has zero constant coefficient and strictly positive coefficients in all degrees from one through its dimension. This proves Conjecture 5.3 of Lee, Vindas-Meléndez and Wang in the direction specified by their Theorem 4.19. A swap of a first letter and its entire suffix gives an isomorphic poset. The paper's coefficientwise comparison for the Ehrhart numerators and its consequence for integer dilations are prior results. [Source](https://arxiv.org/abs/2411.18695)

Conjecture 5.3 as printed omits the equal-letter hypothesis used in Theorem 4.19. Without it, applying the involution twice would force equality. Already $L_{LL}(1)=15$ and $L_{LR}(1)=14$, by counting the order ideals of the two source posets. Thus the reverse inequality fails at dilation one, so the literal unoriented reading is false.

## Positive expansion in normalized Jacobi polynomials

For a word of length $n-1$, write $h_w$ for its Ehrhart numerator and
$F_w(v)=((v+1)/2)^n h_w((v-1)/(v+1))$. The ladder gives $J_n(v)=P_n^{(1,1)}(v)/(n+1)=C_n^{(3/2)}(v)/C_n^{(3/2)}(1)$. This follows from the Narayana formula in the source. Put $J_0=1$ and $J_1=v$. The Jacobi/Narayana identification also appears in Braun and Jal. Say that a polynomial is Jacobi-positive when its $J_k$ coefficients are nonnegative. The classical linearization formula below shows that products preserve this property. [Braun and Jal](https://arxiv.org/abs/2607.00922)

Define the raising and lowering operators by
$$
RJ_k=A_kJ_{k+1},\qquad LJ_k=B_kJ_{k-1},\qquad
A_k=\frac{k+3}{2k+3},\quad B_k=\frac{k}{2k+3}.
$$
Here $LJ_0=0$. The Gegenbauer three-term recurrence says that multiplication by $v$ is $R+L$.

For $k\ge0$, $t\ge1$ define
$$
D_{k,t}=J_kJ_t-R(J_kJ_{t-1}).
$$
We claim that $D_{k,t}$ and, for $t\ge2$, $D_{k,t}-B_kD_{k-1,t-1}$ are Jacobi-positive. Terms with $k-1<0$ are omitted. To prove this, write $k=a+c$, $t=b+c$, $s=a+b$, $N=a+b+c$. As $a,b,c$ range through nonnegative integers with $k,t$ fixed, $s$ ranges over the support of $J_kJ_t$. Its coefficient $H(a,b,c)$ at $J_s$ is
$$
\frac{s+\lambda}{N+\lambda}
\frac{(\lambda)_a(\lambda)_b(\lambda)_c(2\lambda)_N}{a!b!c!(\lambda)_N}
\frac{k!t!}{(2\lambda)_k(2\lambda)_t},\qquad \lambda=\tfrac32 .
$$
This is the ultraspherical product linearization with the basis normalized at $1$. It is positive on the stated support. All other terms in the two differences have support contained in it, as follows from the range $|k-t|,|k-t|+2,\dots,k+t$. [Gegenbauer product formula, DLMF 18.18.22](https://dlmf.nist.gov/18.18.E22)

The coefficient removed by $R$ is $A_{s-1}H(a,b-1,c)$ when $b>0$, and zero when $b=0$. Dividing it by $H$ yields
$$
\beta(a,b,c)=\frac{s+2}{2s+3}\frac{2N+3}{2N+4}\frac{2b}{2b+1}\frac{t+2}{t}.
$$
Set $\beta(a,0,c)=0$. Likewise $B_kH(a,b,c-1)/H=\beta(a,c,b)$ for $c>0$, with zero contribution when $c=0$. For fixed $a,b$ with $b\ge1$, the logarithmic derivative of $\beta$ in $c$ is
$$
\frac{2}{(2N+3)(2N+4)}-\frac{2}{t(t+2)}<0.
$$
Thus $0\le\beta(a,b,c)\le\beta(a,b,0)=(b+2)/(2b+1)\le1$. This proves the first claim. For the mixed difference, let $\beta=\beta(a,b,c)$ and $\gamma=\beta(a,c,b)$. At $b,c\ge1$ its coefficient divided by $H$ equals
$$
1-\beta-\gamma+\beta\,\beta(a,c,b-1)
\ \ge\ (1-\beta)(1-\gamma)\ \ge\ 0 .
$$
The cross term is obtained by first dividing by $H(a,b-1,c)$; the coefficient $B_k$ is unaffected by this change. If $b$ or $c$ vanishes, at most one loss term survives, with ratio at most one. This proves both claims.

We now show that $F_w$ is Jacobi-positive and, for any word containing a letter, so is $F_w-RF_{w'}$, where the prime removes its last letter. The diamond case gives $J_1$. For a single constant run the assertion follows from $J_n-RJ_{n-1}=(1-A_{n-1})J_n$. Suppose $P=F_A$, $Q=F_{A'}$ for a nonempty prefix $A$, and append a run of a different letter of length $m-1\ge1$. By induction on the number of runs, $P,Q,S=P-RQ$ are Jacobi-positive. For the intermediate prefix containing $t-1$ letters of the appended run, $1\le t\le m$, the source's maximal-subladder recurrence (Theorem 4.14) gives
$$
G_t=QJ_t+(P-vQ)J_{t-1}=QJ_t+(S-LQ)J_{t-1}.
$$
At $t=1$ this is just $G_1=P$; at $t=m$ it is $F_w$. Expand $S=\sum s_kJ_k$ and $Q=\sum q_kJ_k$. For $2\le t\le m$ we obtain
$$
G_t-RG_{t-1}=\sum_k s_kD_{k,t-1}
+\sum_k q_k\bigl(D_{k,t}-B_kD_{k-1,t-1}\bigr).
$$
The two claims imply Jacobi positivity of every difference, and hence of each $G_t$ starting at $G_1$. This completes the induction.

## A weak order polynomial with positive coefficients

Suppose a nonempty poset of size $d$ has an Ehrhart numerator $h$ of degree $h_0$ with $d\ge 2h_0+2$. Suppose its transform $F$, defined with exponent $h_0$, is Jacobi-positive. We show that its weak order polynomial $\Omega(x)$ has strictly positive coefficients in degrees $1,\dots,d$.

Each $J_j$ has nonnegative coefficients in the Chebyshev basis of the second kind. Indeed, writing $v=(y+y^{-1})/2$, the coefficient at $y^{a-b}$ for $a+b=j$ is a positive constant times $u_a u_b$, where $u_i=(3/2)_i/i!$. The Gegenbauer generating function gives this formula by factoring into $(1-yt)^{-3/2}(1-y^{-1}t)^{-3/2}$. The ratios $u_{i+1}/u_i=1+1/(2i+2)$ decrease with $i$, so the symmetric Laurent row increases from the edge toward the center. Its successive differences are therefore nonnegative, and they are precisely the coefficients of $U_i(v)=y^i+y^{i-2}+\cdots+y^{-i}$. Also the top coefficient of $F$ in this basis is positive, since the leading coefficient in $v$ is $2^{-h_0}h(1)>0$.

For a single $U_j$ term, substituting $v=(1+z)/(1-z)$ gives a contribution to $h$ of
$$
\tfrac12(1-z)^{h_0-j}\sum_{i=0}^j {2j+2\choose2i+1}z^i .
$$
This follows from $U_j((y+y^{-1})/2)=(y^{j+1}-y^{-j-1})/(y-y^{-1})$ by setting $y=(1+\sqrt z)/(1-\sqrt z)$. Put $D=d-h_0+j$, $B=D+1-(2j+2)>0$, and $A=B+2j+2$. Since $\Omega(x)$ is the Ehrhart value at $x-1$, its contribution at a positive integer $x$ is
$$
\tfrac12[w^{2x-1}](1-w)^{-A}(1+w)^{-B}.
$$
In fact the odd coefficients of $(1-w)^{-(2j+2)}(1-w^2)^{-B}$ have the displayed odd-binomial numerator over $(1-z)^{D+1}$.

At pole order $r\le B$, the coefficient of $(1-w)^{-r}$ is $2^{-(A+B-r)}\binom{A+B-r-1}{B-1}$, and that of $(1+w)^{-r}$ is $2^{-(A+B-r)}\binom{A+B-r-1}{A-1}$. Their ratio is $\prod_{i=1}^{r-1}(A-i)/(B-i)\ge1$. For $B<r\le A$ there is only the first term, with positive coefficient. At the odd index $2x-1$ the two corresponding coefficients subtract, leaving a nonnegative multiple of $\binom{2x+r-2}{r-1}$. For $r=1$ they cancel. For $r\ge2$ that polynomial is $2x(2x+1)\cdots(2x+r-2)/(r-1)!$, positive in each degree from $1$ through $r-1$. Thus the $U_j$ term has a positive ordinary coefficient at every degree from one through $D$. The top term $j=h_0$ gives $D=d$. Equality for positive integer $x$ identifies the polynomials, proving the assertion.

## Application to a suffix swap

Write $n$ for the number of doubleton ranks of the snake. The dimension is $d=2n+2$. The [maximal-overlap identity](generalized_snake_swap.md) expresses the oriented difference as a nonempty sum of weak order polynomials $\Omega_R(x)$. Its indices are intervals $[l,r]$ of doubleton ranks containing the changed junction strictly in their interior and satisfying the overlap conditions given there. An interval of three ranks around the junction always qualifies. Each $R$ is an ordinal sum of the exterior prefix, a singleton, the rectangle $[2]\times[r-l]$, another singleton, and the exterior suffix. It has $d$ vertices.

With natural labels ordered by summand, the linear extensions of an ordinal sum concatenate independently and no descent crosses the join. The Ehrhart numerator therefore factors into the numerators of the summands. In particular, adjoining a single element above or below a whole poset leaves this numerator unchanged. The prefix has the initial endpoint and the first $l-1$ doubleton ranks. If $l-1\ge1$, capping it by a top endpoint produces the generalized snake truncated to those ranks. The suffix has the final endpoint and $n-r$ doubleton ranks, with the same property after reversing the rank order. To see it independently of the direction in which the word was read, each pair of consecutive doubleton ranks has three covers and hence exactly one missing pair. In growing such a strip from a capped first rank, its next missing pair uses either the same vertex of the intervening rank as the preceding missing pair or its other vertex. The two letter choices realize those two possibilities. The choice at the first join is immaterial up to exchanging the first two vertices. Thus every capped contiguous strip is a generalized snake. If the exterior contains zero doubleton ranks it is simply a singleton. Finally, the rectangle has $r-l-1$ doubleton ranks and is the ladder. Its numerator is Narayana, also obtained by counting descents of the two-row rectangular standard Young tableaux.

The degrees of these three nontrivial numerator factors are $l-1$, $r-l-1$, and $n-r$, respectively. Thus $h_0=n-2$, the transformed numerator of $R$ is their product, and $d\ge2h_0+2$. Each factor is Jacobi-positive by the recurrence argument, and their product is Jacobi-positive by linearization. Every summand $\Omega_R(x)$ therefore has strictly positive coefficients in all positive degrees through $d$, proving the theorem.

The same weak-order argument applies to the original generalized snakes themselves with $h_0=n$ and $d=2n+2$. It proves that their weak order polynomials are strictly positive in every degree above zero, and after translating by one it also gives all the strict Ehrhart inequalities of Conjecture 5.2.

[Exact checks of the Jacobi identities, weak order polynomials, and swap differences](generalized_snake_jacobi.py)
