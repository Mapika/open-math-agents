# Global optimality of the first isolated cut in geometric Max-Cut

Let the vertices of the complete graph be $0,\ldots,n-1$. In lexicographic order on edges, the weights are consecutive powers of $r>1$, starting with the largest. Write $C_k=\{0,\ldots,k-1\}$ for a prefix cut. Marić determines the maximum among prefix cuts and conjectures they also attain the unrestricted maximum for $n\ge7$. The following result settles the complete interval where $C_1$ wins among prefixes. [Marić, Theorem 4.10 and Conjecture 5.1](https://arxiv.org/html/2603.08876v1)

**Theorem.** Put $m=n-2\ge5$ and $q=1/r$. The cut $C_1$ attains the unrestricted maximum if and only if
\[
 q^m\sum_{h=1}^{m}q^h\le1.
\]
The left side is strictly increasing on $0<q<1$ and ranges from zero to $m$. Equality is the transition between $C_1$ and $C_2$. When the inequality is strict, $C_1$ is the unique optimum up to taking its complement.

**Proof.** Write $w_{ij}=a_iq^j$ for $i<j$, absorbing the common scale into the $a_i$. Comparing first entries in adjacent rows gives $a_{i+1}/a_i=q^{n-i-2}$. For $j\ge1$ let
\[
 D_j=\frac{1}{a_0}\left(\sum_{i=1}^{j-1}a_i+a_j\sum_{h=1}^{n-1-j}q^h\right).
\]
In the last row the second sum vanishes, so $a_{n-1}$ may be defined by the same recurrence. The quantity $D_j$ is the ratio of the total weight from $j$ to the other vertices in $\{1,\ldots,n-1\}$ to the weight $w_{0j}$. Moving just $j$ to the side of $0$ changes the cut weight by $w_{0j}(D_j-1)$. Moving a set of vertices changes the weight by the sum of the individual changes minus twice the total edge weight inside the moved set. Consequently $C_1$ is optimal exactly when every $D_j\le1$. In particular $D_1=q^m\sum_{h=1}^{m}q^h$ gives the necessary condition.

The largest $D_j$ occurs at an endpoint. For $1\le j\le n-2$ put $t=n-2-j$ and $S_t=1+\cdots+q^{t-1}$, with $S_0=0$. Direct subtraction gives
\[
 D_{j+1}-D_j=\frac{a_j}{a_0}(1-q)(S_{t+1}-qS_t^2).
\]
For $t\ge1$ the ratio $S_{t+1}/S_t^2=1/S_t+q^t/S_t^2$ strictly decreases as $t$ increases. At $t=0$ the difference is positive. Thus, as $j$ increases, the differences can change sign only from negative to positive. It suffices to check $D_{n-1}$.

Set $z=q^m$. The normalized $a_1,\ldots,a_m$ start at $z$, and their successive ratios are $q^{m-1},q^{m-2},\ldots,q$. The average of the first $h$ of the exponents $m-1,m-2,\ldots,1$ is at least $m/2$ whenever $1\le h\le m-1$. Hence
\[
 D_{n-1}=\sum_{i=1}^m a_i/a_0\le z\sum_{h=0}^{m-1}(\sqrt z)^h <\frac{z}{1-\sqrt z}.
\]
If $D_1\le1$, the arithmetic-geometric mean inequality gives
\[
 1\ge q^m\sum_{h=1}^m q^h\ge m q^{(3m+1)/2},\qquad z\le m^{-2m/(3m+1)}\le5^{-5/8}<3/8 .
\]
The final strict inequality follows from $5^5 3^8>8^8$. Since $3/8+\sqrt{3/8}<1$, this implies $D_{n-1}<1$. Together with the endpoint maximum this proves sufficiency. If $D_1<1$, every singleton change strictly reduces the weight, as does every nonempty set of changes. If $D_1>1$, moving vertex 1 gives a strictly better cut. This proves the theorem.

The intervals in which the best prefix has size at least two remain open in general.
