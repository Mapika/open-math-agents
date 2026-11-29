# The open chamber in Jovovic's four-by-four matrix problem

Fix positive integers $a<b<c$. In the normalized symmetric matrix with first row $(0,a,b,c)$ let $d,e,f$ denote its off-diagonal entries in the bottom-right three-by-three block. The open chamber requires $d,e,f$ and all three remaining diagonal entries to be positive. The origin is then the unique zero. A permutation minimizing the first entry must preserve the first row and first column indices separately. The strictly ordered top row then forces the column order, and the strictly ordered first column forces the row order. Thus every such matrix is canonical for the independent row and column action in [Jovovic's A052281](https://oeis.org/A052281).

There is a short exact fiber formula. Set $A=a-1$, $B=b-1$, $C=c-1$. For $0\le u\le v$ write
\[
S(u,v)=\sum_{t=0}^{u-1}(u-t)(v-t)=\frac{u(u+1)(3v-u+1)}6.
\]
The number of matrices in this fiber is
\[
ABC+S(A,B)+S(A,C)+S(B,C).
\]
Indeed, use signed integer coordinates $i=c-d$, $j=b-e$, $k=a-f$. Upper bounds $i\le C$, $j\le B$, $k\le A$ express positivity of the off-diagonal entries. Positivity of the other diagonal entries is equivalent to $i+j,i+k,j+k\ge1$. If all three coordinates are positive there are $ABC$ possibilities. At most one can be nonpositive. If $i=-t\le0$, both $j,k$ must be at least $t+1$, giving $S(A,B)$ solutions in total. Choosing $j$ or $k$ as the nonpositive coordinate gives the remaining terms. This handles $A=0$ as well.

Put $A=u$, $B=u+v+1$, $C=u+v+w+2$, so $u,v,w\ge0$ independently and the margin is $6+3u+2v+w$. Write $W(u,v,w)$ for the fiber formula. It is a rational polynomial of total degree three. Its coefficient in the Newton basis $\binom ui\binom vj\binom wk$ is $h_{ijk}=(\Delta_u^i\Delta_v^j\Delta_w^k W)(0,0,0)$. The series for the open chamber is consequently
\[
\sum_{i+j+k\le3}h_{ijk}
\frac{x^{6+3i+2j+k}}{(1-x^3)^{i+1}(1-x^2)^{j+1}(1-x)^{k+1}},
\]
using $\sum_{n\ge0}\binom nr y^n=y^r/(1-y)^{r+1}$. Multiplying by $(1-x)^6(1+x)^4(1+x+x^2)^4$ gives
\[
x^6(2+7x+16x^2+40x^3+81x^4+104x^5+100x^6+85x^7+
60x^8+29x^9+11x^{10}+4x^{11}+x^{12}).
\]
The accompanying [standard-library verifier](verify.py) checks the last polynomial arithmetic. Clearing the common denominator $(1-x^3)^4(1-x^2)^4(1-x)^4$ gives polynomials of degree at most 42 on both sides. It therefore suffices to compare 43 distinct rational arguments away from the poles. This supplies an elementary evaluation of H1 in the two-part reduction. The boundary contribution retains the permutation comparison and is evaluated separately in the [full lattice certificate](https://github.com/Mapika/open-math-agents/tree/d14ef6c9e6f16e4fd9fda462de0f7dc72eb8ae70/research/jovovic-semimagic).
