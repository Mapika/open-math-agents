# Testing all last-digit extensions of a fixed Engel prefix

Fix a nondecreasing word of at least two positive integers. Append a digit $x$ at least as large as its last digit, then a digit $t\ge x$, then a constant tail $q>t$. Among all choices of these **three** integers, only finitely many pass the square-root trace equation with a nondistinguished ending. A finite divisor test on the fixed prefix lists all of them. The resulting square can be rational; the original question requires it to be an integer. [Sykora’s question](https://oeis.org/A233592) · [Previous test with the last digit already fixed](terminal-words.md)

Write the matrix of the fixed prefix as $\left(\begin{smallmatrix}A&B\\C&D\end{smallmatrix}\right)$. Form the three positive integers
$$b=AD+BC,\quad a=2AC,\quad d=|AD-BC|.$$
One may divide $a,b,d$ by any positive common divisor. For each integer $1\le j<b$ other than $d$, enumerate the positive divisors $e$ of $|(b-j)(j^2-d^2)|$. For each such $e$, compute
$$
 l=\frac{e+d^2}{j},\qquad x=\frac{l-b}{a},\qquad
 t=\frac{(l-b)(l-j)}{e},\qquad v=\frac{(b-j)(l-j)}{e}.
$$
Keep only integral $l,x,t,v$ with $x$ at least the last prefix digit, $t\ge x$ and $v>0$. The resulting triples $(x,t,t+v)$ are exactly the nondistinguished trace endings. Apply the separate radicand test to the full word ending in $x$ if an integer square is required.

To prove the assertion, set $g=ax$, $l=b+g$ and $v=q-t$. After appending $x$, the two diagonal products of the new matrix sum to $xl$, the doubled product of its right column is $xg$, and its unsigned determinant is $xd$, before common rescaling. Since $(AD+BC)^2-4ACBD=(AD-BC)^2$, the [terminal trace test](terminal-words.md) becomes
$$qg(lt+g)=(l^2-d^2)t^2.$$
Define $j=b-gv/t$, initially a rational number. Expansion of the trace identity gives
$$t(jl-d^2)=g(l-j),\qquad v(jl-d^2)=(b-j)(l-j).$$
In particular $j$ satisfies $j^2-(b+l+vl)j+bl+vd^2=0$. This monic integral polynomial makes $j$ an integer. We have $j<b<l$ and the second identity gives $jl>d^2$, so $j>0$. If $j=d$, the first identity gives $t=g/d$, exactly the distinguished value. Conversely $t=g/d$ forces $j=d$ by the same identity. In every other case
$$(b-j-jv)(jl-d^2)=(b-j)(j^2-d^2)\ne0,$$
so the positive $e=jl-d^2$ occurs in our divisor list. Conversely the displayed reconstruction formulas give $j=b-gv/t$ and $t(jl-d^2)=g(l-j)$; substituting these in the expanded trace identity proves it. In particular every sporadic last digit obeys the explicit bound $ax+b\le d^2+(b-1)\max(b^2,d^2)$.

For the prefix $(1,8,8)$ one may take $(a,b,d)=(180,161,1)$. The earlier example $(x,t,q)=(15,50,52)$ gives $j=53$ and $e=151632$. The bounds still depend on the proper prefix, so the two universal claims in the official reduction remain open.
