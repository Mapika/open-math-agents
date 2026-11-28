# Prefix and suffix sum counterexamples at every length

Gyan Ranjan Rout asks for positive odd-length counterexamples in the comments to [MathOverflow 501760](https://mathoverflow.net/questions/501760). DSM had already disproved the original conjecture with two length-four examples. The first of DSM’s examples extends to every length $k\ge4$.

Put $t=k-4$ and let $1^t$ denote $t$ consecutive entries equal to one. Take
$$
\begin{array}{ll}
 A=(1,1,1^t,2,3), & A'=(2,1,1^t,3,1),\\
 B=(3,1,1^t,2,1), & B'=(1,1,1^t,3,2).
\end{array}
$$
These four sequences have the prescribed matching interiors and the same pooled endpoint multiset on the two sides. For $k=5$, for instance, the tuples are $(1,1,1,2,3)$, $(2,1,1,3,1)$, $(3,1,1,2,1)$ and $(1,1,1,3,2)$.

Represent a multiset of sums by the polynomial whose coefficient of $z^j$ is the multiplicity of $j$. Let $P_I(z)$ encode all prefix sums of an interior $I$, including the empty and full prefixes. Write $R_I(z)$ for its suffix counterpart. The multiset polynomial for $(x,I,y)$ is
$$z^xP_I(z)+z^yR_I(z)+2z^{x+\sum I+y}.$$
Swapping its endpoints changes the old polynomial minus the new one by $(z^x-z^y)(P_I-R_I)$.

For $I=(1,1^t,q)$, subtracting the suffix sums from the prefix sums cancels the empty and full terms and gives
$$P_I-R_I=(z-z^q)(1+z+\cdots+z^t).$$
The changes from $A$ to $B$ and from $A'$ to $B'$ thus add to zero, since
$$(z-z^3)(z-z^2)+(z^2-z)(z-z^3)=0.$$
This verifies the required pooled equality including every multiplicity.

Both $\mathcal N(A)$ and $\mathcal N(A')$ contain 2 exactly once. For $A$ it is the prefix $1+1$, and for $A'$ it is the first entry alone. In $B$ no prefix or suffix sums to 2, and in $B'$ both the prefix $1+1$ and the terminal entry 2 do. Positivity excludes further possibilities. Hence the unordered pair of individual multisets differs. Reversing any entire tuple preserves its own multiset and cannot change the conclusion.

## A family that also works for maximum multiplicities

The pooled equality above adds multiplicities, consistent with Rout's acceptance of DSM's first example. One can also interpret multiset union as taking the larger multiplicity. During independent review, a second construction emerged that works under both conventions.

Use DSM's other length-four example. For every $t=k-4\ge0$, take
$$
\begin{array}{ll}
 A=(2,10,100^t,3,6), & A'=(3,2,100^t,6,10),\\
 B=(6,10,100^t,3,2), & B'=(10,2,100^t,6,3),
\end{array}
$$
where $100^t$ denotes a string of $t$ entries equal to 100. In a tuple $(x,y,100^t,z,w)$, the prefix and suffix sums together are precisely the following list, with all repetitions retained:

- The endpoints $x,w$.
- The two progressions $x+y+100j$ and $z+w+100j$ for $0\le j\le t$.
- The values $100t+x+y+z$ and $100t+y+z+w$.
- Two copies of $100t+x+y+z+w$.

On either side the endpoint offsets are $2,3,6,10$, the progression offsets are $5,9,12,16$, and the three-entry offsets are $11,15,18,19$. Each occurs once. These three sets and the common total offset 21 are pairwise disjoint modulo 100. A progression never repeats an entry. Thus in the pooled multiset all entries away from $100t+21$ have multiplicity one. Both spectra on each side contain $100t+21$ twice. It follows that additive pooling and maximum-multiplicity pooling each agree across the two sides, including when $t=0$.

Only $A$ and $B$ have a sum of 2. Of those two, only $A$ has a sum of 12. Hence the unordered spectrum pairs are different under both readings.
