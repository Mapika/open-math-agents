# The explicit connection after the factorial moments

Use the graphs, marks, moment functional and two boundary lines in [the moment-plane construction](fibers.md). Substitute $x=q^2$ and $w=s/q$. For each graph $g$ write $H_g=b-g$ and $t_g=((x+1)m+x+g)/(2x)$. Over $K=\mathbb Q(q,s)$ the eleven states are
$$
B_i=I\left(\frac{1/H_{g_i}-1/H_{g_*}}{m-\gamma_i}\right)\quad(i=+,-),\quad
B_*=I(1/H_{g_*}),\quad W(d)=I_y(1/(y-d)),\quad 1.
$$
Here $\gamma_i$ is the mark on line $i$. The seven different values of $d$ are the four graph intersections on each boundary in the original boundary variable $y$, merging one common intersection. Thus $m=y$ on the first boundary and $m=xy$ on the second. The first six entries (counting the two line roots separately on each edge) come from the line intersections and $p$ or $p/x^2$, and the shared seventh parameter is $p(x-p)/(x(p+x))$. All seven tend to infinity as Laurent germs at $s=0$ over $\mathbb Q(q)$, making the coefficientwise factorial moments well defined.

The [generator](connection.py) computes $\partial_q B=M_q B$ and $\partial_s B=M_s B$ for the column of eleven states, as well as a row for each of $I(G_e)$. It independently checks $\partial_s M_q-\partial_q M_s+M_qM_s-M_sM_q=0$. Each line residue of $G_e$ equals a constant times $1/(m-\gamma_i)$. Its residue cancels the opposite residue of the parabola because $g_i(\gamma_i)=g_*(\gamma_i)$. The remaining polynomial numerator on the parabola is at most linear in $m$ and reduces by the identity for $C$ below.

## Bulk derivatives

A dot denotes $q$ or $s$ differentiation at fixed $m,b$. At fixed original $u,v$, the frame velocities are $U=\dot x u$, $V=\dot x(m-1+(1-3x)u)$. Set $\ell=-\dot x(1/x+1/(x-1))$. For each branch use $f=1/(m-\gamma)$ or $f=1$. The derivative of $f/H_g$ in the moving frame equals
$$
\frac{\dot f+(\ell-\dot t_g)f}{H_g}
+ D_m(Uf/H_g)
+ D_b\left((V-\dot g)f/H_g-\dot x f/x\right).
$$
Indeed $\partial_m U+\partial_b V=-\ell$, and the two frame twists multiply $f/H_g$ by $\dot x(m+b)/(2x^2)$. The $b-g$ part and the parameter derivative of the double pole give the displayed $D_b$ primitive. This is a rational-function identity before moment evaluation.

For any $C=C(m)$ add the identity
$$
D_m(C/H_g)+D_b(g'C/H_g)=(C'-t'_gC)/H_g,
$$
where a prime denotes $m$ differentiation. For the marked pole take $C_1=-\dot\gamma f$ to cancel its double pole. The remaining numerator is $(\ell-\dot t_g-t'_g\dot\gamma)f$. Its residue at $\gamma$ is $\ell-\partial(t_g(\gamma))$, the same on the line and parabola since their values coincide at the mark. Subtract this scalar multiple of the corresponding marked state. The remaining numerator is polynomial in $m$. For the Gaussian state take $C_1=0$ and use the polynomial $\ell-\dot t_g$. For each remaining polynomial $h$, divide by the linear map $C_2\mapsto C'_2-t'_gC_2$ using its leading term. On a line the remainder vanishes because $t'_g$ is a nonzero constant. On the parabola at most its constant remainder survives. This contributes the Gaussian state. The full certificate in this step uses $C=C_1+C_2$.

## Boundary terms

At boundary $k$, the operators $D_m,D_b$ in the previous formulas give one-variable moments with coefficients $(a_m,a_b)$ equal to $(-1/(2x),1/(2x(x-1)))$ and $(-1/2,-1/(2(x-1)))$, respectively. At $b=E_k(m)$ the boundary integrand equals
$$
\frac{a_m(Uf+C)+a_b((V-\dot g)f+g'C)}{E_k-g}-a_b\dot x f/x.
$$
Its two signed branch contributions at a common mark cancel their univariate marked poles. In the $D_m$ primitive, the residues of $(Uf-\dot\gamma f)/H_g$ agree at the mark. In the $D_b$ primitive the only additional marked-pole coefficient is proportional to $-\dot g(\gamma)-g'(\gamma)\dot\gamma$, also equal on both graphs. Thus only simple poles at the graph intersections can remain. Each displayed rational function is bounded at $m=\infty$: the polynomial primitive $C_2$ is constant on a line and at most linear on the parabola. The residue at each graph intersection is given by the numerator divided by $(dm/dy)(E_k'-g')$. Evaluating at $y=0$ and subtracting the sum of the pole fractions there obtains the constant part of the combined rational function. The generator does this addition linearly before combining the branches. For each boundary state, integration by parts gives $\dot W(d)=-\dot d\,(W(d)+1/d)$. This constructs the matrices without treating the formal moment as an improper analytic integral.
