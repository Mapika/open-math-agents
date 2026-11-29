# A square root cannot first become periodic at index four

Use zero-based indices in Sykora's square-root Engel continued fraction. If the digits of a positive nonsquare integer first become periodic at index four, monotonicity makes them constant from that point on. Write the initial digits as $m,c,a,t$, followed by a constant digit $q>t$. Here $1\le c\le a\le t$. In fact the following stronger assertion holds: for the word $(m,c,a)$, every integral terminal pair passing the trace test satisfies
$$t=2a(c+1),\qquad q-t=2c.$$
Consequently every such ending is distinguished. The [length-three distinguished-word proof](terminal-words.md) excludes integer radicands, so a periodic integer square root with preperiod at most four already has preperiod two.

Put $b=2c+1$, $g=a(b+1)$ and $L=g+b$. After canceling the common positive factor $mc$ from the coefficients of the [terminal trace equation](terminal-words.md), one gets $q(Et+G)=Ht^2$, where $E=aL$, $G=ag$ and $H-E=Z=b(a+1)-1$. Write $v=q-t>0$. Then
$$r=Zt-Ev-G=Gv/t>0$$
is an integer. Define the rational number $h=b-r/a$. Multiplying the definition of $r$ by $G$ and using $tr=Gv$ gives $t(ZG-Er)=G(G+r)$. Substituting $r=a(b-h)$ into this identity and into $tr=Gv$ yields
$$t(hL-1)=g(L-h),\qquad (b-h)t=gv.$$
Eliminating $t$ gives $v(hL-1)=(b-h)(L-h)$. In particular $h$ is a rational root of the **monic integral** polynomial
$$X^2-(b+L+vL)X+bL+v,$$
so $h$ is an integer. Since $h<b<L$, the equation gives $hL>1$ and hence $1\le h<b$.

If $h>1$, the integer $s=b-h-hv$ satisfies
$$s(hL-1)=(b-h)(h^2-1)>0.$$
However, $h(b-h)\le b^2/4<L$, since $L=a(2c+2)+2c+1$ and $a\ge c$. The right side is strictly less than $hL-1$. This would put the integer $s$ strictly between zero and one. Thus $h=1$ and the two linear identities give $t=g$ and $v=b-1$, as asserted. All arguments include $c=a=1$. The longer preperiods remain open. [Sykora's original paper](http://ebyte.it/stan/2013_BlazysExpansions.pdf) · [A233592](https://oeis.org/A233592) · [Arithmetic reduction](https://github.com/lefttosolve2/open-math-agents/pull/124488)
