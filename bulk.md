# Eliminating the three bulk states

Let $A(s)=\sum_{n\ge0}a(n)s^n$. In the preceding [connection](connection.md) write $Y$ for the column of eleven states and $A_e(q,s)$ for the row representing $I(G_e)$ at $x=q^2,w=s/q$. The ordered-list formula gives
$$
 A(s)=\operatorname{CT}_q \big((A_0+s q^{-2}A_1)Y\big).
$$
All original coefficients before applying the connection are Laurent polynomials in $q$, so extracting their constant term commutes with replacing $q$ by $1/q$. For the order-82 polynomial recurrence $Q=\sum_{j=0}^{82}Q_j(n)S^j$ use its differential transform $L=\sum_j s^{82-j}Q_j(\theta-j)$, where $\theta=s\partial_s$. Apply $L$ to the row for $A(s)$, differentiating its coefficients and using the $s$ matrix on $Y$. Write the resulting row as $qR$ so the desired constant term is $\operatorname{res}_q RY$. This always means first expanding at $s=0$.

Under $q\mapsto1/q$, interchange $u,v$. Then $m,b,g_i,\gamma_i$ go to $m/x,b/x^2,g_i/x^2,\gamma_i/x$. The bulk states at $1/q$ become $x^3 B_+,x^3 B_-,x^2 B_*$, the two edges exchange and the corner stays fixed. The normalized edge parameters on the original-variable edges are permuted accordingly. The signs in the residue folding come from applying inversion to the constant-term integrand $q R(q)Y(q)$ **before** accounting for its measure $dq/q$. Replace $R$ by the average of itself and $q^{-2}R(1/q)$ times this basis change. This preserves $LA(s)$.

Let $D=M_q$. Seek rational $c_+,c_-,c_*$ such that subtracting $\partial_q(c_+B_++c_-B_-+c_*B_*)$ eliminates the three bulk components. The folded residual at index $j$ after the earlier components are cleared is denoted $r$. For $j=+, -, *$, the generator checks
$$
 D_{jj}=J'/J-h',\qquad
 J=1/(x(x-1))\ 	ext{on the lines},\qquad J=q/(x(x-1))\ 	ext{on the parabola}.
$$
Here primes denote $q$ differentiation at fixed $s$. Set $h=t_j(\gamma_j)$ for the lines and $h=t_*(m_0)$ for the unique zero $m_0$ of $\partial_m t_*$. The rational functions $h$ are Laurent polynomials in $q$. After gauging with $z=Jc$, the required equation is $z'-h'z=Jr$. For each of the three steps, $Jr$ is a Laurent polynomial over $\mathbb Q(s)$. Cancel the highest $q$ power in the residual with $-h'$ times one monomial of $z$, repeating until the residual vanishes. The [bulk checker](bulk.py) verifies this last assertion over the exact rational function field for the supplied order-82 operator. It also checks each original differential identity by direct substitution after undoing the gauge. Thus it computes rational primitives of the three bulk components without supposing the order-82 recurrence for the counts.

The remaining edge and corner coefficients $E_i$ multiply seven $W(d_i)$ and the scalar 1. Their rational one-forms can be exported alongside the three primitives. At this stage
$$
 LA(s)=\operatorname{res}_q\left(\sum_{i=3}^9 E_iW(d_i)+E_{10}\right).
$$
Each formal coefficient of a $q$ derivative has zero residue; rational poles of its primitive pose no problem. Further evaluation of the edge and corner residues determines whether this expression is the required initial polynomial.
