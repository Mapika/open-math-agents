# A modulo-25 improvement

The adjacent-basin lower bound in branching.md holds with the larger exponent
\(\delta=0.3766493121\ldots\), where \(s=2^{-\delta}\) is the unique solution in \((0,1)\) of
\[
 s^4+\frac{s^4}{1-s^3}=1.
\]
The left side strictly increases from zero to infinity, so the exponent is well-defined.

Call a node ordinary if its label is 3 modulo 5, and favorable if its label is 8 modulo 25. An ordinary node always has a favorable left child: its second application of \(T\) produces an integer \(5k+2\), and \(T(5k+2)=25k^2+25k+8\). A favorable node has a right child of cost exactly one because \(U(25k+8)\equiv-(5k+2)\equiv3\pmod5\). Every other right child costs at most four, as before.

Allow costs 3 and 4 for the two outgoing edges at ordinary nodes and costs 3 and 1 at favorable nodes. A tree rooted at any ordinary node has, within cost \(t\), at least \(A_t\) descendants counting its root. Favorable roots allow at least \(B_t\). For negative integer \(t\) set both counts to zero. The following recursions give lower bounds, since the left subtree always has favorable root and the right subtree always has ordinary root:
\[
 A_t=1+B_{t-3}+A_{t-4},\qquad B_t=1+B_{t-3}+A_{t-1}\quad(t\ge0).
\]
A favorable node can also be treated as ordinary when bounding its descendants: for this bound one simply uses the ordinary upper allowance of four elementary steps on its right edge.

Set \(b=s/(1-s^3)\). Then \(1=s^3b+s^4\) and \(b=s^3b+s\). Choose \(c>0\) sufficiently small to have \(A_t\ge c s^{-t}\) and \(B_t\ge c b s^{-t}\) for \(0\le t\le3\). The recurrences prove both inequalities for all nonnegative integers by induction. The existing decoding and size bounds apply unchanged: each node of cost at most \(t-4\) has one child of each prescribed basin order within cost \(t\). Thus each order contributes \(\gg (\log X)^\delta\) pairs with first entry at most \(X\).
