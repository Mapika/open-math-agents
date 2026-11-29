# A lower bound for consecutive pairs in two of White's basins

Let \(f(y)=q(q^2-y)\), where \(q=\lceil\sqrt y\rceil\). Let \(A\) and \(B\) be the positive cycles through 2079 and 5832, respectively. Carl R. White recorded these two cycles and conjectured infinitely many adjacent starts with nonzero orbits. The previously established lift \(T(z)=z^2+z+2\) gives such a family. [White's sequence](https://oeis.org/A219960) · [First differences](https://oeis.org/A219961).

For each of the two orders \((A,B)\) and \((B,A)\), let \(P(X)\) count the integers \(y\le X\) such that \(y\) and \(y+1\) eventually reach the first and second indicated cycles, in that order. Then, separately for each order,
\[
 P(X)\gg (\log X)^\delta,\qquad 8^{-\delta}+16^{-\delta}=1,
 \qquad \delta=0.2877607870\ldots.
\]
Here \(\delta\) is the unique positive solution. The implied constants are absolute.

For \(z\ge5\), \(T(z)\) returns to \(z\) in two steps via \(z^2-1\). Its successor returns to \(z+1\) in three steps via \((z+1)(z-2)\) and \(z(z+2)\). For a second construction suppose \(z\equiv3\pmod5\) and put
\[
 U(z)=(5z)^2-\frac{z+2}{5}.
\]
Both \(U(z)\) and \(U(z)+1\) have ceiling root \(5z\), because \(1<(z+2)/5<2(5z)-1\) for the admissible values \(z\ge8\). Hence
\[
 \begin{aligned}
 U(z)&\longmapsto z(z+2)=(z+1)^2-1\longmapsto z+1,\\
 U(z)+1&\longmapsto z(z-3)=(z-1)^2-(z+1)
       \longmapsto z^2-1\longmapsto z .
 \end{aligned}
\]
The ceiling root of \(z(z-3)\) is \(z-1\) since \(z(z-3)-(z-2)^2=z-4>0\). Thus \(T\) preserves the order of the two basins and \(U\) reverses it.

The map \(T\) acts on residues modulo five by \(0\mapsto2,1\mapsto4,2\mapsto3,3\mapsto4,4\mapsto2\). From any residue it reaches 3 within three applications, and from 3 it returns after three applications. Start at \(z_0=T(2222)\), which has residue 3. The seed 2222 reaches 2079 in two steps, and 2223 reaches 5832 in three. The respective periods are 38 and 6, so the basins are distinct. These finite seed checks use only integer square roots.

At every node of residue 3 choose either of two children. The left child applies \(T\) three times. The right child applies \(U\), then applies \(T\) the least number of times necessary to return to residue 3, which requires between zero and three applications. The two children have opposite basin orders.

Distinct paths give distinct starting integers. From an image \(y\) let \(q=\lceil\sqrt y\rceil\). A final \(T\) step gives \(q^2-y=q-2\) and determines its parent \(z=q-1\). A final \(U\) step gives \(q^2-y=(z+2)/5<q-2\) and determines its parent \(z=q/5\). Both maps strictly increase, so decoding stops at the initial node. The elementary word over \(T,U\) uniquely specifies the sequence of left and right choices: at a node, its next letter selects the child, whose full string of letters is determined by the current node.

Assign costs 3 and 4 to left and right edges, respectively. Every path uses at most its total cost in elementary steps. Write \(F(t)\) for the number of finite words of cost at most \(t\), including the empty word. With \(F(t)=0\) for negative integers, one has \(F(t)=1+F(t-3)+F(t-4)\) for \(t\ge0\). If \(\lambda=2^\delta\), then \(\lambda^{-3}+\lambda^{-4}=1\). Taking a small positive constant \(c\) so that \(F(t)\ge c\lambda^t\) for \(0\le t\le3\), induction proves the same bound for all \(t\ge0\). Each node of cost at most \(t-4\) has a child of either prescribed basin order of cost at most \(t\); these children are distinct for distinct parent nodes.

For \(z\ge5\), both elementary maps are at most \(25z^2\) on their domains. Every node of cost at most \(t\) therefore gives a starting integer at most \((25z_0)^{2^t}\). For sufficiently large \(X\) take \(t=\lfloor\log_2(\log X/\log(25z_0))\rfloor\). Each basin order occurs for at least \(F(t-4)\gg\lambda^t\gg(\log X)^\delta\) distinct starting integers up to \(X\), as asserted.
