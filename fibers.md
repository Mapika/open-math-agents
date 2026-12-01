# Reducing the two factorial moments of A110128

Use $G_e(t;x,u,v)$ and the coefficientwise functional $I(u^iv^j)=i!j!$ from [the ordered-list construction](diagonal.md). This note shows that both $I(G_e(w^2))$ lie in a **common differential space of dimension at most 18** over $k=\mathbb Q(x,w)$, closed under parameter derivatives in $x,w$. One constant term in a single auxiliary variable remains to obtain the ordinary parity generating series. The construction below reduces derivatives by univariate partial fractions.

## Partial fractions in the moment variables

Set $m=xu+v$, $b=(x-1)m-2x(x-1)u-x$. This is an invertible affine change over $k$. The characteristic cubic is $r^3-ar^2-br-c$ with $a=m-x-1,c=-xm$. Write $p=1/w^2$. There are three possible poles as a rational function of $b$. They are the two lines and the parabola
$$
g_r=r^2+(x+1)r+m(x/r-r)\quad(r=1/w,-1/w),\qquad g_*= -p+x m(m-x-1)w^2+x^2m^2w^4.
$$
Indeed at $b=g_r$ the characteristic cubic has root $r$. At $b=g_*$ two roots have product $p$, and the third is $c/p$. Each pole is simple over $k(m)$. Put $S=a-c/p=(1+xw^2)m-x-1$, $m_r=(x+1+2r)/(1+xw^2)$. Then
$$
G_e(w^2)=\sum_{j=+,-,*}\frac{R_{j,e}(m)}{b-g_j(m)},
$$
where for the two lines
$$
R_{r,e}=-\frac{r^e(r+x)^2(r+1)^2}{2(2r^2+(x+1)r-m(r+x/r))},
$$
and for the parabola
$$
R_{*,e}=-\frac{(2\text{ if }e=0,\ S\text{ if }e=1)(p+xS+x^2)(p+S+1)}{S^2-4p}.
$$
Thus each line residue has one possible finite $m$-pole, $m_r$, while the parabola residue has the two $m_r$.

To derive these residues let $s_1,s_2,s_3$ be the cubic roots and $h_i=(s_i+x)(s_i+1)/\prod_{j\ne i}(s_i-s_j)$. Partial fractions of the column series give $H_h=\sum h_i s_i^h$. For a line pole only $h_i^2s_i^e/(1-w^2s_i^2)$ contributes, with $s_i=r$. Implicit differentiation gives $\partial_b s_i=s_i/(3s_i^2-2as_i-b)$, yielding $R_{r,e}$. For the parabola take $s_1s_2=p$, $s_1+s_2=S$, $s_3=c/p$. The numerator of the cross term is $h_1h_2(s_1^e+s_2^e)$, and the derivative of its denominator $1-w^2c/s_3$ at the pole is $1/((s_3-s_1)(s_3-s_2))$. This gives the stated $R_{*,e}$. At $b=\infty$ the roots have asymptotics $\pm\sqrt b+O(1)$ and $O(1/b)$ for generic fixed $m,x,w$. The corresponding $h_i$ are $O(1),O(1),O(1/b)$. In the spectral sum for either parity every term tends to zero, so there is no polynomial part.

## Integration by parts with boundaries

For polynomial coefficients, $I((\partial_u-1)f)=-I_v(f(0,v))$ and $I((\partial_v-1)f)=-I_u(f(u,0))$, where the one-variable functionals send a monomial of degree $k$ to $k!$. In particular the following two operators integrate to boundary terms:
$$
D_b=\partial_b-1/(2x),\qquad D_m=\partial_m-(x+1)/(2x).
$$
In fact $D_b=-(\partial_u-1)/(2x(x-1))+(\partial_v-1)/(2(x-1))$ and $D_m=(\partial_u-1)/(2x)+(\partial_v-1)/2$. The two edges $u=0,v=0$ correspond respectively to $b=E_1=(x-1)m-x$ and $b=E_2=-(x-1)m-x$.

Work branch by branch. For $g=g_j$ use fractions in $m,b$ with arbitrary powers of $b-g(m)$ in the denominator and finite $m$-poles only at that branch's designated $m_r$. Differentiation with respect to the parameters at fixed $u,v$ preserves this class, since the derivatives of $m,b$ are affine in $m,b$. Modulo terms $D_b f$ every such fraction reduces to $h(m)/(b-g(m))$. Indeed the nonzero constant twist reduces all polynomials in $b$, and differentiating $(b-g)^{-k}$ reduces all poles of order at least two. The reductions preserve the allowed $m$-poles. For the surviving simple pole, the identity
$$
D_m\big(f/(b-g)\big)+D_b\big(g'f/(b-g)\big)
=\frac{f'-((x+1)+g')f/(2x)}{b-g}
$$
reduces the remaining $m$-calculation to one variable. At each allowed finite $m$-pole a derivative reduces every order exceeding one. The polynomial twist $((x+1)+g')/(2x)$ is constant and generically nonzero for both lines, so all polynomial parts reduce there. It has degree one for the parabola, so reduction leaves at most a constant polynomial. The resulting bulk basis contains one simple $m$-pole on each line and two simple $m$-poles plus a constant on the parabola, for **five states** after applying $I$.

On edge $i$, the certificates just used have possible finite poles at $m_+,m_-$ and the zeros of $E_i-g_j$ for $j=+,-,*$. The degrees of those three polynomials in $m$ are at most $1,1,2$. Hence their squarefree union with the two marked points has degree at most six. For $u=0$ one has $m=v$ and the induced twist is $\partial_m-1$. For $v=0$ one has $m=xu$ and the twist is $\partial_m-1/x$. Reduction under these operators leaves at most six simple-pole states per edge, plus the evaluation at $m=0$. Equivalently, if the squarefree denominator on an edge is $d(m)$, the proper simple-pole representatives have the form $h/d$ with $\deg h<\deg d$. Differentiating with respect to parameters preserves the allowed poles and the same reduction applies. All corner evaluations are scalars in $k$. Thus $5+6+6+1=18$ states suffice.

All integrations by parts here are formal coefficientwise identities. In the $w$-expansion, $b-g_j$ has leading term $\pm w^{-2}$ independent of $m,b$, and $m_r$ has a pole at $w=0$. On substituting either edge, $E_i-g_j$ still has leading term $\pm w^{-2}$ independent of $m$. In particular all its roots escape to infinity in the $w$-adic sense (clearing $w^{-2}$ gives constant nonzero reduction for bounded $m$). All inverses occurring in the reductions have Laurent expansions whose coefficients are polynomials in $m,b$ over $\mathbb Q(x)$, since their denominators comprise these factors and nonzero elements of $k$. Evaluation at the corner is likewise defined. No integration of a divergent series or exchange of analytic limits is needed.

Finally set $x=q^2$, $w=s/q$. The desired parity series in $s^2$ is the constant term in $q$ of $q^{-2e} I(G_e(w^2))$. Indeed each original $w^{2h}$ coefficient is a polynomial in $x$ and this extracts its $x^{h+e}$ coefficient. Eliminating this last variable, with a specific certificate for Kauers's operator or an independently proved right factor implying it and suitable initial terms, remains open. The dimension 18 does not bound the order after this last elimination.

The [symbolic checker](fibers.py) verifies the two partial fraction identities in $\mathbb Q(x,w,m,b)$ and factors every graph-edge intersection over $k$. The two line intersections on edge 1 are $r(r+1)/(r-1)$ and those on edge 2 are $r(r+x)/(r-x)$ for $r=\pm1/w$. The parabola intersects edge 1 at $p,\ p(x-p)/(x(p+x))$ and edge 2 at $p/x,\ p(x-p)/(p+x)$.
