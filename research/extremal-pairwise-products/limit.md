# The asymptotic constant in Schoenfield’s extremal product sequence

Let \(a(n)\) be the least possible largest member of an integer tuple \(k_1>\cdots>k_n>0\) for which \(k_j k_n> k_{j+1}^2\) for every \(1\le j<n\). Then
\[
\lim_{n\to\infty}\frac{a(n)}{2^{n-1}}=e.
\]
Jon E. Schoenfield’s 2015 OEIS entry suggests the limit 1, supplies the first 36 values and records the fixed-bottom recurrence used below. The separate conjecture about realizing all orderings of pairwise products with this largest member remains open here. [A259762](https://oeis.org/A259762) · [Registered ordering problem](https://github.com/lefttosolve2/open-math-agents/pull/73853).

Write \(m=n-1\). For a fixed positive integer \(x=k_n\), take \(b_0=x\) and \(b_{i+1}=\lfloor b_i^2/x\rfloor+1\). This is the least possible next member when reading the tuple from its smallest end. The map is increasing in the weak sense and \(b_{i+1}>b_i\), so \(a(n)=\min_{x\ge1} b_m\).

Since \(b_i\ge x\), we have
\[
 b_{i+1}+1\le b_i^2/x+2\le (b_i+1)^2/x.
\]
Iteration gives \(b_m+1\le x(1+1/x)^{2^m}\). Choosing the integer \(x=2^m\) proves \(\limsup a(n)/2^m\le e\).

For the reverse inequality write \(d_i=b_i-x\). Then
\[
 d_{i+1}=2d_i+\lfloor d_i^2/x\rfloor+1,\qquad d_i\ge 2^i-1 .
\]
Fix \(t\ge1\), set \(c=2^t-1\) and consider \(m>t\). The inequality \(b_{i+1}\ge b_i^2/x\) now gives \(b_m\ge x(1+c/x)^q\), where \(q=2^{m-t}\). Over all positive *real* \(x\), the last expression is minimized at \(x=c(q-1)\). Indeed its derivative has the sign of \(x-c(q-1)\). Consequently, uniformly in the original choice of integer \(x\),
\[
 \frac{b_m}{2^m}\ge (1-2^{-t})\left(1+\frac1{q-1}\right)^{q-1}.
\]
Let \(m\) grow with \(t\) fixed, and then let \(t\) grow. This proves the matching lower bound. The last published term gives \(93398744563/2^{35}\approx2.718261\).
