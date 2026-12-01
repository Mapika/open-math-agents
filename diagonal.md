# An algebraic pair underlying A110128

Let $a(n)$ count permutations of $[n]$ such that $|\pi(i+2)-\pi(i)|\ne2$ whenever $i+2\le n$. For $e=0,1$ there is an algebraic series $J_e\in\mathbb Q[u,v][[z]]$ of degree exactly 12 over $K=\mathbb Q(z,u,v)$ for which
$$
a(2h+e)=\mathcal L([z^h]J_e),\qquad \mathcal L(u^i v^j)=i!j!.
$$
Both series belong to one explicitly constructed $K$-vector space of dimension at most five that is stable under each of $\partial_z,\partial_u,\partial_v$. The factorial functional acts on each coefficient separately. The degree and dimension statements concern $J_e$, before applying the factorial functional.

## Ordered intervals

Put $F(w)=w(1-w)/(1+w)$. In the [interval formula](modular.md), a selected path-edge component of length $s$ carries weight $[w^s]F(w)$ including both orientations when $s>1$. Write the components in their order on each of the two value parity paths. A component from the first position path contributes $uF(xw)$, and one from the second contributes $vF(w)$. The ordered list for a value path of length $h$ has polynomial enumerator
$$
H_h=[w^h]\frac1{1-uF(xw)-vF(w)}.
$$
The two lists distinguish every component by its place on a value path. If there are $i,j$ components from the two position paths, assigning their orders on those paths gives $i!j!$ possibilities. For $n=2h+e$ the value path lengths are $h+e,h$. Taking the coefficient of $x^{h+e}$ fixes the length of the first position path, and the total size fixes the second. Hence
$$
J_e=\sum_{h\ge0}z^h[x^{h+e}]H_{h+e}H_h.
$$
The component rearrangement and inclusion–exclusion benchmarks come from [Tauraso](https://arxiv.org/abs/math/0507293) and [Spahn–Zeilberger and Matsuo](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/perms.html). Padhi established general holonomicity using interval seams and a factorial transform. [Padhi’s paper](https://github.com/jaideepsaipadhi/restricted-permutations-holonomicity)

## The constant term

Set $m=ux+v$, $a=m-x-1$, $b=-x+ux-ux^2+vx-v$ and $c=-xm$. Then
$$
\sum_{h\ge0}H_hw^h=\frac{(1+xw)(1+w)}{1-aw-bw^2-cw^3}.
$$
Write $G_e(t)=\sum_{h\ge0} H_{h+e}H_h t^h$. Let $r_i$ be the three roots of $r^3-ar^2-br-c$. Generically the roots are distinct and nonzero, so $H_h$ is a linear combination of $r_i^h$. The six products $r_ir_j$ with $i\le j$ give a common denominator for both $G_e$. The factors for $i=j$ and $i<j$ are respectively
$$
D_1=1-(a^2+2b)t+(b^2-2ac)t^2-c^2t^3,\qquad D_2=1+bt+ac t^2-c^2t^3.
$$
Writing $D=D_1D_2$, the numerator $N_e$ is the part of $D\sum_{h=0}^5 H_{h+e}H_h t^h$ of degree at most five. Thus $G_e=N_e/D$ and $J_e=\mathrm{CT}_x\,x^{-e}G_e(z/x)$, taking the $z$-series expansion first.

Set $A=x^2D_1(z/x)$, $B=xD_2(z/x)$. Direct expansion shows these are polynomials in $x$ of degrees four and two, with $A|_{z=0}=x^2$ and $B|_{z=0}=x$. At $u=2,v=3,z=2$ they specialize to
$$
16x^4-74x^3+49x^2-116x+36,\qquad -44x^2-115x-102.
$$
These are squarefree, coprime and both have nonzero constant term. The same conditions therefore hold generically. Fix generic finite $u,v$ and take $z$ sufficiently small and nonzero. On $|x|=1$, Rouché's theorem shows that two roots $\alpha_1,\alpha_2$ of $A$ and one root $\beta$ of $B$ lie inside. The $t$-series for $G_e$ converges uniformly on this contour at $t=z/x$, since $D$ has constant coefficient one and bounded remaining coefficients there. Cauchy's constant term integral equals the sum of the residues of $r=x^{-e-1}G_e(z/x)$ inside. Its possible poles are at zero and the roots of $A,B$.

For $T=A,B$, compute the polynomial $C_T=((Tr)/T')\bmod T$ in $K[x]/(T)$, after canceling the factor $T$ in $Tr$. Only denominators coprime to $T$ occur. At a root of $T$, $C_T$ evaluates to the residue there, also when the pole is removable. Let $c_0=\operatorname{res}_{x=0}r\in K$. This gives the identity of germs and hence of series
$$
J_e=c_0+C_A(\alpha_1)+C_A(\alpha_2)+C_B(\beta).
$$
The two root choices have at most $\binom42\binom21=12$ conjugates. Since $\deg C_A\le3$ and $\deg C_B\le1$, both parity functions belong to
$$
V=\operatorname{span}_K\{1,\alpha_1+\alpha_2,\alpha_1^2+\alpha_2^2,\alpha_1^3+\alpha_2^3,\beta\}.
$$
For each derivation $\delta$ above and each $k\ge1$, reduce $-kx^{k-1}(\delta T)/T'$ modulo $T$. At a root $\theta$ this equals $\delta(\theta^k)$ by implicit differentiation. For $A$ sum the two evaluations, replacing the constant coefficient by twice its value. This gives a rational five-by-five differential system, even if the chosen spanning functions have a dependency.

## Sharpness of the algebraic degree

For each parity form the monic polynomial whose 12 roots, with multiplicity, are all the candidate residue sums obtained by varying the two root choices. Symmetry gives coefficients in $K$. At the displayed specialization its coefficients are regular. Indeed they are symmetric rational expressions in the individual roots, and one can invert the leading coefficients, discriminants, resultant of the two polynomials and their constant coefficients there. Those suffice also for the residue at zero, obtained by finite Laurent expansion. Any monic factors over $K$ have coefficients integral over the local ring at this point, hence in that ring since it is integrally closed. Specialization preserves the degree of both monic factors.

The [exact checker](diagonal.py) computes the two specialized polynomials and checks their irreducibility over the rationals. For reproducibility let $P(y)=y^4-s_1y^3+s_2y^2-s_3y+s_4$ be the monic resultant polynomial for the four $C_A$ values and let $Q$ be its quadratic analogue for $B$. To obtain the six sums of pairs of roots of $P$, substitute $Y=s_2-t(s_1-t)$ in
$$
Y^3-s_2Y^2+(s_1s_3-4s_4)Y-(s_1^2s_4+s_3^2-4s_2s_4).
$$
Indeed if $t=p_1+p_2$ then $Y=p_1p_2+p_3p_4$, one of the three quartic-resolvent roots. Calling the resulting sextic $S(t)$, the monic resultant $\operatorname{Res}_t(S(y-t-c_0),Q(t))$ gives all 12 sums. For both $e=0$ and $e=1$ the degree is 12 and rational factorization yields a single irreducible factor of multiplicity one. This proves sharpness over $K$ for each parity.

To prove the [registered integer recurrence](https://github.com/lefttosolve2/open-math-agents/pull/117346) using this system, a further step is needed to eliminate the two factorial moments and certify the specified operator with its initial terms.
