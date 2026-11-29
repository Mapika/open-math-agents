# Square roots with two leading terms in the Engel continued fraction

In his 2013 paper, Stanislav Sykora asked whether arbitrarily large nonsquare integers have a Blazys expansion with exactly two leading terms before the constant tail. He also conjectured that no other positive preperiod occurs. Write the nonsquare integer as $k=m^2+d$ with $m=\lfloor\sqrt{k}\rfloor$ and $1\le d\le2m$. Then **the expansion is periodic from index two if and only if $d\mid2m^2$.** In that case its complete digit sequence, starting at index zero, is
$$m,\quad j,\quad 2j,\quad 2j,\ldots,
\qquad j=2m^2/d.$$
Since $j\ge m\ge1$, its least preperiod is exactly two. Every $m^2+1$ supplies an example, proving the unboundedness conjecture on page 10. Moreover, **a nonsquare integer cannot have least preperiod three**. The possible preperiods greater than three remain an open part of Sykora's question. [Sykora's paper](http://ebyte.it/stan/2013_BlazysExpansions.pdf) · [A233592](https://oeis.org/A233592) · [Registered formulation](https://github.com/lefttosolve2/open-math-agents/pull/87575)

Put $x_0=\sqrt{k}$, $b_i=\lfloor x_i\rfloor$, and $x_{i+1}=b_i/(x_i-b_i)$. The $x_i$ stay irrational and exceed one. As $x_{i+1}>b_i$, the digits are nondecreasing, so any eventually periodic digit sequence is eventually constant. Under the substitution $t=1/x$ this is the Engel continued fraction. Purely periodic tails and their quadratic fixed points were already described for that map. For completeness, if all digits from index $i$ equal $B$, then $x_j=B+B/x_{j+1}$ for $j\ge i$. Consequently
$$
 |x_j-x_{j+1}|=\frac{B}{x_{j+1}x_{j+2}}|x_{j+1}-x_{j+2}|
 \le \tfrac12|x_{j+1}-x_{j+2}|,
$$
since $x_{j+1}x_{j+2}=B(x_{j+2}+1)\ge2B$. The differences are bounded by one. Iteration forces all these complete quotients to be equal, and the common value $T$ satisfies $T^2=BT+B$. [Hartono's account, chapter 3](https://repository.unsri.ac.id/23471/1/its_hartono_20030203.pdf)

Let $z=\sqrt k$, $y=x_1=m/(z-m)$. Rationalization gives $d y^2-2m^2 y-m^2=0$. If $x_2=T$ is fixed with digit $B$ and $a=b_1$, then $y=a+a/T$ gives $y^2-a y=a^2/B$. Subtract the two quadratics. Since $y$ is irrational, their linear coefficient must cancel, so $da=2m^2$. Conversely, if $d j=2m^2$, then
$$x_1=j+\frac{m}{z+m},\qquad
x_2=\frac{j(z+m)}m=2j+\frac{2m}{z+m}.$$
Both displayed fractional parts are strictly between zero and one, and $x_3=2j/(x_2-2j)=x_2$. This proves the criterion, as well as the assertion about the least preperiod.

Suppose now that index three starts a constant tail for the first time. Set $c=b_1$, $a=b_2$, and $q=b_3$. We must have $q>a$. Indeed, if $q=a$ then $x_2=a+a/x_3=x_3$ already. Trace and norm below are taken in $\mathbb Q(\sqrt k)$. For a step backwards $L=p+p/Y$ they obey
$$\operatorname{Tr} L=2p+p\,\operatorname{Tr}(Y)/\operatorname{Nm}(Y),\qquad
\operatorname{Nm} L=p^2(1+(\operatorname{Tr}(Y)+1)/\operatorname{Nm}(Y)).$$
The terminal pair for $x_3$ is $(q,-q)$. For $x_2$ the pair is $(a,-a^2/q)$; for $x_1$ it is $(2c-cq/a,\ c^2(1-q(a+1)/a^2))$. Finally $x_0=m+m/x_1$ has trace zero. This forces
$$q\big((2c+1)a+2c\big)=2(c+1)a^2.$$
With $v=q-a\ge1$ this becomes $a[a-2c-(2c+1)v]=2cv$. The bracket is a positive integer, so $a\le2cv$. Yet positivity of the bracket gives $a>2c+(2c+1)v>2cv$, a contradiction.
