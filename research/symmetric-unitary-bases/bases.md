# Orthogonal symmetric-unitary bases from skew Hadamard matrices

Let $S_n$ be the space of complex symmetric $n$-by-$n$ matrices with inner product $\langle A,B\rangle=\operatorname{tr}(AB^*)$.

**Theorem.** Suppose $n\ge3$ is odd, there is a real skew Hadamard matrix of order $n+1$, and there is a real Hadamard matrix of order $m=(n+1)/2$. Then $S_n$ has an explicit orthogonal basis of $nm$ symmetric unitary matrices. In particular such a basis exists in every dimension $2^s-1$ for $s\ge2$. This settles infinitely many odd composite dimensions, including $2^{2k}-1$ for every $k\ge2$.

**Orthogonal diagonal vectors.** A skew Hadamard matrix $H$ of order $n+1$ has entries in $\{1,-1\}$ and satisfies $HH^T=(n+1)I$, $H+H^T=2I$. Conjugation by a diagonal sign matrix puts its first row in the form $(1,1,\ldots,1)$. Removing the first row and column from $H-I$ gives a real skew matrix $Q$ with zero diagonal and off-diagonal entries $\pm1$. Since $(H-I)(H-I)^T=nI$, its blocks give $Q\mathbf1=0$ and $QQ^T=nI-J$, where $J$ is the all-ones matrix. Set
$$
D=\frac{\sqrt{n(n+2)}\,I+\sqrt n\,Q+iJ}{n+1}.
$$
The last two terms in the numerator are skew-Hermitian. Since $QJ=JQ=0$ and $J^2=nJ$, direct multiplication gives $DD^*=2nI/(n+1)$. Also $|D_{aa}|=1$ and $|D_{ai}|=1/\sqrt{n+1}$ for $i\ne a$.

**Matchings.** Index the coordinates by $\mathbb Z/n\mathbb Z$. For each $a$, the involution $i\mapsto 2a-i$ fixes $a$ and partitions the other coordinates into $m-1$ pairs. Each unordered pair of distinct coordinates belongs to exactly one such matching since $2$ is invertible modulo $n$.

Construct $m$ matrices for each $a$. Label the matching's pairs by $e=1,\ldots,m-1$. Choose a real Hadamard matrix $(h_{ke})$ of order $m$, indexed by columns $0,\ldots,m-1$, and multiply rows by signs so $h_{k0}=1$. In every matrix $U_{ak}$ set the diagonal equal to row $a$ of $D$. For a matched pair $e=\{i,j\}$, put $d_i=D_{ai}$ and $d_j=D_{aj}$. Choose a unit complex number $z_e$ satisfying $z_e^2=-(n+1)d_i d_j$. In positions $ij,ji$ put
$$
(U_{ak})_{ij}=(U_{ak})_{ji}=h_{ke}z_e\sqrt{n/(n+1)}.
$$
All other off-diagonal entries vanish.

The fixed coordinate gives a $1$-by-$1$ unitary block. Both rows of each $2$-by-$2$ block have norm one; their inner product vanishes because $d_i\overline{z_e}+z_e\overline{d_j}=0$. Each $U_{ak}$ is therefore symmetric and unitary. Different matchings have disjoint off-diagonal support, and their diagonal vectors are orthogonal. Within one matching the Hilbert–Schmidt inner product of rows $k,l$ is
$$
\frac{2n}{n+1}\left(1+\sum_{e=1}^{m-1}h_{ke}h_{le}\right)=n\,\delta_{kl}.
$$
The $nm=n(n+1)/2$ matrices are an orthogonal basis of $S_n$.

**Which dimensions permit this support pattern?** Fix any partition of the edges of $K_n$ into $n$ near-perfect matchings, labeled by their distinct omitted vertices. Call a basis supported on this partition if all off-diagonal entries of each of its matrices lie in a single matching. For odd $n\ge3$, such an orthogonal symmetric-unitary basis exists if and only if the following two conditions hold:

1. There is a real Hadamard matrix of order $m=(n+1)/2$.
2. There is an $n$-by-$n$ unitary matrix $W$ with $|W_{ai}|^2=(1+n\delta_{ai})/(2n)$.

Equivalently, the matrix halfway between the identity and the flat doubly stochastic matrix is unistochastic, in condition 2. Sufficiency is the preceding construction using $D=\sqrt{2n/(n+1)}W$. It works for the given partition because it uses only its disjointness and each matching's omitted coordinate.

For necessity, assign every basis matrix to a matching supporting it, assigning any diagonal-only matrix arbitrarily. Each matching is represented, since each of its edges must occur somewhere for the matrices to span $S_n$. Groups over distinct matchings have orthogonal diagonal vectors, as the off-diagonal supports are disjoint. Every matrix has a nonzero diagonal vector, of modulus one at the omitted coordinate. There are $n$ groups in an $n$-dimensional diagonal space, so each group's diagonal vectors span one line. Multiply each matrix by a phase to make its omitted diagonal entry one. Within a given group the diagonal vectors are now identical, say $d$. The group lies in an $m$-dimensional space spanned by this diagonal and one symmetric coordinate matrix per edge. Each group contains at most $m$ mutually orthogonal matrices, so all contain exactly $m$ by the total cardinality.

Express the matrices of a group as rows of an $m$-by-$m$ array in the orthonormal coordinate system consisting of the normalized diagonal $d/\|d\|$ and $(E_{ij}+E_{ji})/\sqrt2$ for each matched pair. Its rows are orthogonal with squared norm $n$. Its columns must therefore also be orthogonal with squared norm $n$. The first column is constant $\|d\|$, so $\|d\|^2=n/m$. At an edge $e=\{i,j\}$, unitarity gives $|U_{ij}|^2=1-|d_i|^2=1-|d_j|^2$, independent of the row. The norm of the corresponding column gives $2m|U_{ij}|^2=n$, hence $|d_i|^2=1/(n+1)$. Rescaling the $n$ orthogonal diagonal vectors to unit norm now gives $W$ of condition 2.

All off-diagonal moduli and all diagonal moduli at matched vertices are positive. Writing $U_{ij}=\sqrt{n/(n+1)}z$, the off-diagonal orthogonality equation for its block forces $z^2=-(n+1)d_i d_j$. Each edge therefore admits just two phases, opposite in sign. Multiply each edge column of the coordinate array by a fixed unit phase and divide the whole array by $\sqrt{n/m}$. The result has entries $\pm1$ and orthogonal rows, proving condition 1. In particular a basis with these supports in odd dimension $n>3$ requires $n\equiv7\pmod8$, since a real Hadamard order above two is a multiple of four. To see the latter fact, normalize one row to all ones, permute columns to place the positive signs of a second row first, and use orthogonality of a third row to both to see that each half has equally many signs of either kind.

**An infinite family.** If $H$ is a real skew Hadamard matrix of order $h$, then
$$
\begin{pmatrix}H&H\\-H^T&H^T\end{pmatrix}
$$
is skew Hadamard of order $2h$, by block multiplication and $H+H^T=2I$. Starting with $[1]$ gives both required matrices when $n=2^s-1$. More generally, any skew Hadamard matrix of order $h$ gives the theorem in every odd dimension $2^j h-1\ge3$ with $j\ge1$. The first family includes arbitrarily large composite dimensions because $2^{2k}-1=(2^k-1)(2^k+1)$.

**Relation to earlier results.** The original question asks for every positive dimension and gives the even-dimensional matching construction and a three-dimensional example. Girard and collaborators identify the basis condition with minimal mixed-unitary rank $n(n+1)/2$ of the symmetric Werner–Holevo channel. Levick and Rahaman give bases for primes $n\equiv7\pmod8$ using Grassmannian packings, and Qiyuan Ma's November 2026 preprint gives odd dimensions through 67. Kocák and Niepel give real optimal Grassmannian simplex packings using two Hadamard matrices together with a related one-factorization. Zhang and Ge give further Grassmannian packings from combinatorial designs. Real equiangular projections of the required rank and cardinality already imply the symmetric-unitary conclusion by the theorem of Levick and Rahaman. Here the factorization can be chosen independently of the matrices, the necessity argument applies to every fixed near-factorization, and the explicit construction includes composite orders such as $255$, $511$ and $1023$. The existence question with unrestricted supports in arbitrary odd dimension remains open. [Original question](https://mathoverflow.net/questions/316985) · [Girard et al., Theorem 19](https://arxiv.org/abs/2003.14405) · [Levick and Rahaman, Theorem 3.8 and Corollary 3.12](https://arxiv.org/abs/2105.00975) · [Ma, Theorem 10](https://hexagonmath.org/pdf/2611.00505v1) · [Kocák and Niepel](https://doi.org/10.1007/s10801-016-0702-x) · [Zhang and Ge](https://doi.org/10.1007/s10623-017-0362-4)
