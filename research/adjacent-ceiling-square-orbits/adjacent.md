# Consecutive nonterminating orbits in White's ceiling square-root map

Let \(c(n)=\lceil\sqrt n\rceil\) and \(f(n)=c(n)(c(n)^2-n)\). Call a nonnegative integer admissible if its forward orbit never contains zero. Carl R. White conjectured that infinitely many consecutive pairs are admissible. We prove this by constructing a larger admissible pair from any such pair whose first entry is at least five. [White’s A219960, Conjecture 3](https://oeis.org/A219960) · [A219961](https://oeis.org/A219961) · [Registered first-difference statement](https://github.com/lefttosolve2/open-math-agents/pull/72548).

Write \(T(x)=x^2+x+2\). For each integer \(x\ge5\), the two paths under \(f\) are
\[
\begin{aligned}
T(x)&\longmapsto (x+1)(x-1)=x^2-1\longmapsto x,\\
T(x)+1&\longmapsto (x+1)(x-2)\longmapsto x(x+2)=(x+1)^2-1\longmapsto x+1.
\end{aligned}
\]
Indeed, \(T(x),T(x)+1\) lie strictly between \(x^2\) and \((x+1)^2\). The first intermediate on each path lies strictly between \((x-1)^2\) and \(x^2\), since \((x+1)(x-2)-(x-1)^2=x-3>0\). The last intermediate on the second path is one below \((x+1)^2\). These ceiling roots give the displayed transitions directly.

White lists 2222 and 2223 as consecutive entries. The first reaches 2079 in two steps, which returns to itself after 38 steps. The second reaches 5832 in three steps, which returns after six. A positive periodic point cannot visit zero because \(f(0)=0\). These finite checks, reproduced by the accompanying verifier using integer square roots, establish an admissible starting pair.

Now take \(x_0=2222\) and \(x_{m+1}=T(x_m)\). The paths imply inductively that \(x_m,x_m+1\) are admissible, and \(T(x)>x\) makes the pairs unbounded. Two consecutive integers in the ordered enumeration of admissible numbers give a first difference of one. Distinct first entries of the constructed pairs give distinct indices, proving the registered conjecture.

The two coordinates of each constructed pair reach White's same two original cycles. The existence of this family leaves the conjectures about all forward orbits being bounded and about infinitely many distinct nonzero cycles open.
