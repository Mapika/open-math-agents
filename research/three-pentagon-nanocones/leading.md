# Leading terms for three-pentagon nanocones

With $C_0,C_1$ the isomorphism counts of three-pentagon nanocones having minimal side lengths $(n,n,n)$ and $(n,n+1,n+1)$, respectively, we obtain
$$
C_0(n)=\frac{n^3}{9}+O(n^2),\qquad C_1(n)=\frac{n^3}{3}+O(n^2).
$$
These coefficients were predicted by D. S. McNeil's 2011 conjectural generating functions for Nico Van Cleemput's sequences. We use Brinkmann–Van Cleemput's bijection between cones and canonical patches, counting reflections as isomorphisms. Canonical patches have a pentagon on the boundary. We write a directed mark as the choice of a corner and the next side. [A197988](https://oeis.org/A197988) · [A198014](https://oeis.org/A198014) · [Brinkmann–Van Cleemput](https://doi.org/10.1016/j.dam.2011.06.014) · [Van Cleemput, §5.3 and Corollary 6.3.26](https://biblio.ugent.be/publication/3052922/file/4336115.pdf).

**Marking a rim defect.** Count marked fillings whose first side contains a pentagon. Fix the ordered triple of initial side lengths. Write $x$ for the number of hexagons traversed up to the first pentagon along that directed side. For $0<x<s_1$, the boundary left after taking that pentagon is the ordered four-tuple
$$
(a_0,b_0,c_0,d_0)=(s_1-1-x,\ s_2,\ s_3-1,\ 1+x).
$$
Throughout, marks on a four-sided remainder designate a specific side, read in a specific direction. Strip the entire designated side whenever it contains only hexagons. Reset the mark to the parallel replacement of that same side, with the same direction, instead of advancing to the next side as the standard spiral would. After $j$ such strips, write $y$ for the hexagons preceding the first pentagon on that designated side. This process must terminate by strict decrease of the number of faces. Terminal linear cases allow a direct reading from their straight chain.

When a designated side $(a,b,c,d)$ contains only hexagons, its successor in this fixed order is given in the four rows of the following table. They apply while the designated side is positive and the four-sided patch exists. Two consecutive zero sides cannot occur with two pentagons. The isolated linear option when $b=d=0$ and $a=c$ is the specified straight chain. [Graves–McLoud-Mann, proof of Lemma 2.3](https://amc-journal.eu/index.php/amc/article/download/231/170) · [Van Cleemput, §§5.3.3 and 5.3.5](https://biblio.ugent.be/publication/3052922/file/4336115.pdf).

| Adjacent sides | New sides |
| --- | --- |
| $b,d>0$ | $(a+1,b-1,c,d-1)$ |
| $b>0,d=0$ | $(a,b-1,c-1,0)$ |
| $b=0,d>0$ | $(a,0,c-1,d-1)$ |
| $b=d=0$ | $(a-1,0,c-2,0)$ |

Equivalently, with $E=(j-b_0)_++(j-d_0)_+$, the new tuple is $(a_0+j-E,(b_0-j)_+,c_0-E,(d_0-j)_+)$. At the first strip with a pentagon and $0<y<a$, its partial side operation leaves
$$
z=(a-1-y,b,c,d-1,1+y)\quad(d>0),\qquad
z=(a-1-y,b,c-1,0,y)\quad(d=0).
$$
These include $b=0$. In the large-scale domains below $a,c$ stay positive until the last strip, and $c$ at every preceding strip is at least its final value. The inverses of the hexagon strip and of the partial pentagon move glue every permissible marked filling back to a filling of the original boundary, as in the cited construction. Thus lattice triples can be counted in either direction. At an endpoint $x=0,s_1$ or $y=0,a$, use the applicable special rule. Per triple there are only boundedly many possibilities: a five-sided remainder has one unmarked filling and at most ten directed marks. For an end move that itself finishes a linear patch there is just its uniquely prescribed chain. The possible $x,j,y$ are all $O(n)$ from the transition table, or from decrease of the sum of the side lengths on each full strip. Thus endpoint triples and any bounded-width layer about a fixed nontrivial plane account for $O(n^2)$.

For nonnegative sides $z$, a single-pentagon filling exists exactly when $z_i\le z_{i+2}+z_{i+3}$ for all five cyclic indices. There is a unique unmarked filling: such a patch contains $\Omega_1$, a single pentagon, so the uniqueness of the cone-tip patch in the nonempty five-sided class applies. Straight chains satisfy the same bound. When the tuple has trivial dihedral stabilizer there is exactly one directed marking realizing the specified ordered tuple. [Graves–McLoud-Mann, Theorem 3.6](https://amc-journal.eu/index.php/amc/article/download/231/170) · [Graver–Graves–Graves, Lemma 16(1) and Figure 5](https://jegraver.expressions.syr.edu/wp-content/uploads/2013/07/39-FullerenePatchesII.pdf).

**Scaled region.** In this paragraph $x,j,y,a,b,c,d$ denote lengths divided by $n$. All possible initial orders have original side lengths $n+O(1)$. Ignoring errors $O(1/n)$, the starting remainder equals $(1-x,1,1,x)$. The following three successive ranges give its sides exactly in the scaling limit.
$$
\begin{array}{c|cccc}
0<j<x&1-x+j&1-j&1&x-j\\
x<j<1&1&1-j&1+x-j&0\\
1<j&2-j&0&2+x-2j&0
\end{array}
$$
We retain $0<x<1$ and $a,c>0$. In each range the scaled five-tuple is $(a-y,b,c,d,y)$. Its feasibility and $0\le y\le a$ are exactly
$$
a\ge c,\qquad
\max(0,a-c-d,b-d)\le y\le\min(a,a+b-d,b+c).
$$
The first range contributes zero volume because $a-c=j-x<0$. In the second range the bounds reduce to
$$
x\le j\le1,\qquad \max(1-j,j-x)\le y\le\min(1,2+x-2j).
$$
In the third they reduce to $1\le j\le 4/3$ and $j-x\le y\le 2+x-2j$ with $0\le x\le1$. On the interiors of these two solids all five side-feasibility inequalities are strict. The additional nonnegativity restrictions on $a,c$ and the admissibility of every preceding strip hold there by the table. A repeated zero in the third range is structural; the only possible reflection preserving those two zero positions would require $a-y=y$. In the second range any accidental equality of two side coordinates away from the structural zero lies on a proper plane. Outside these exceptional planes and the boundaries just described, the ordered five-tuple has one directed filling. All operations differ from their rescaled approximations by bounded additive errors in unscaled lengths: this follows from the displayed positive-part formula, including either shift of an initial length by one. Consequently the number of marked fillings for this fixed initial order is  $Vn^3+O(n^2)$, where $V$ is their combined volume. Indeed finitely many bounded-width planar strips contain $O(n^2)$ lattice triples, and elsewhere the exact feasibility tests agree with the limiting ones. Counting unit cubes crossing the finitely many boundary faces gives the same $O(n^2)$ error in replacing lattice points by volume.

For completeness, integrate in $x,y$ at fixed $j$. In the second range its sectional area is $j^2$ for $0\le j\le1/2$. For $1/2\le j\le1$ it is
$$
j(1-j)+\int_{\max(0,(3j-2)/2)}^{2j-1}(2+2x-3j)\,dx .
$$
The integral over $0\le j\le1$, splitting also at $2/3$, is $7/36$. The third area is $\int_{(3j-2)/2}^1(2+2x-3j)\,dx$. Integrated from $1$ to $4/3$, it gives $1/36$. Thus $V=2/9$.

**Removing the mark.** Patches with a boundary pentagon at a corner contribute $O(n^2)$ by first marking that corner: the first defect rank is fixed, the second is at most the quadratic area, and at most ten final marks remain. If two distinct pentagons lie on the original rim, both occur in the first shell of any standard marked outer spiral by Van Cleemput’s shell decomposition. There are at most as many first-shell faces as boundary vertices, hence $O(n)$. The first two pentagon ranks are consequently both $O(n)$, allowing a bounded number of candidates per pair. [Van Cleemput, §5.5 on shell order and Table 6.11 on area](https://biblio.ugent.be/publication/3052922/file/4336115.pdf).

On the remaining patches a single side has a single interior rim pentagon. Its two directions give two distinct directed marked classes unless a reflection fixes that side and its pentagon; the pentagon must then be its middle face. Such midpoint configurations contribute $O(n^2)$ by fixing $x$ and using the area bound for the second rank. A patch automorphism fixing a directed boundary edge is trivial by successive face adjacency. Finally there is one ordered side-length triple for $e=0$ and three for $e=1$. After dividing the sum of the respective marked counts by two we obtain the stated coefficients. The argument leaves the $O(n^2)$ terms, and hence McNeil’s full generating functions, open.
