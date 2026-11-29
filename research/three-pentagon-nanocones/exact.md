# Three pentagons in a nanocone: both boundary generating functions

Nico Van Cleemput’s A197988 and A198014 count isomorphism classes of nanocones with three pentagons, with reflections identified. D. S. McNeil conjectured both generating functions in October 2011. Write $e=0,1$ for the respective canonical patch boundaries $(n,n+e,n+e)$, $n\ge1$, and $C_e(n)$ for the counts. Then
$$
\sum_{n\ge1} C_0(n)t^n=\frac{t(t^7+t^5+t^4+2t^3+2t+1)}{D(t)},\qquad
\sum_{n\ge1} C_1(n)t^n=\frac{t(3t^5+2t^4+5t^3+6t^2+6t+2)}{D(t)},
\qquad D(t)=(1-t)^4(1+t)^2(1+t+t^2).
$$
[Symmetric sequence](https://oeis.org/A197988) · [Near-symmetric sequence](https://oeis.org/A198014).

## Marked boundaries and the last pentagon

A side is the portion between consecutive break-edges (edges between two vertices of degree two); a side of length $s$ has $s$ vertices of degree three. A directed break-edge specifies which side to traverse and in which direction. The initial degree word is the cyclic concatenation of $2(23)^{s_i}$. Brinkmann and Van Cleemput classify these cones by a unique canonical patch of the specified boundary with a pentagon on the outer rim. In counting arbitrary fillings of that boundary, those without a rim pentagon are exactly the fillings obtained by adding one full hexagonal layer to a patch with each side reduced by one. This correspondence respects every boundary symmetry and directed mark. The cases $(0,0,0)$ and $(0,1,1)$ have no fillings with three pentagons (the former would be linear and the latter violates Graves–McLoud-Mann Lemma 2.4). We may therefore take the difference of successive arbitrary-filling counts, or equivalently multiply their series by $1-t$. [Brinkmann–Van Cleemput](https://doi.org/10.1016/j.dam.2011.06.014) · [Van Cleemput, §§5.3, 6.3, Corollary 6.3.26](https://biblio.ugent.be/publication/3052922/file/4336115.pdf).

For five nonnegative side lengths $z_1,\ldots,z_5$ there is one marked filling if $z_i\le z_{i+2}+z_{i+3}$ for every cyclic index, and zero otherwise. Existence is Graves and McLoud-Mann’s Theorem 3.6. Unmarked uniqueness follows from Graver–Graves–Graves Lemma 16(1), since every one-pentagon patch contains the one-face cone tip $\Omega_1$. Here are details ensuring uniqueness even if the side word itself has symmetries. Compare two fillings of the same ordered word, and choose the same positive side in both. Two consecutive zeros force a specified chain, including the singleton case. In every other case, if the pentagon meets the chosen first side then $z_1=z_3+z_4$, and its distance from the $(z_5,z_1)$ corner is $z_2+z_3-z_5$, by the boundary case in the proof of Lemma 2.2 of Graves–McLoud-Mann. Stripping this side leaves a hexagonal patch with uniquely determined directed boundary. If the side is entirely hexagonal then stripping it decreases $z_3+z_4-z_1$ by exactly one in each of the four possible zero-neighbor cases in the same lemma. Thus for $z_3+z_4-z_1=0$ the all-hexagon branch is impossible, and for positive difference the pentagon branch is impossible. Two fillings undergo the same forced strip, with deterministic reattachment on the marked word; induction on the combined number of faces proves uniqueness. The zero-defect terminal is the unique hexagonal-lattice polygon with the given ordered sides whenever the six directions close, including straight chains and a singleton hexagon. It follows in particular that a reflection of the word extends to a reflection of its unique directed filling. [Graves–McLoud-Mann, Lemmas 1.3, 2.1–2.3 and Theorem 3.6](https://amc-journal.eu/index.php/amc/article/download/231/170) · [Graver–Graves–Graves, Lemma 16](https://jegraver.expressions.syr.edu/wp-content/uploads/2013/07/39-FullerenePatchesII.pdf) · [Van Cleemput, §5.3.1](https://biblio.ugent.be/publication/3052922/file/4336115.pdf).

## The identity symmetry

Let $M_e(n)$ count canonical fillings with their entire boundary identified with a fixed oriented template. To count all fillings first, choose the side of length $n$ between equal neighbors. After $h$ all-hexagon strips parallel to this side, the sides are $(s,t,t)=(n+h,n+e-h,n+e-h)$. We stop at the first strip with a pentagon, necessarily before $t=0$. If its offset from the initial corner is $x<s$, the remaining ordered four-tuple is $(s-1-x,t,t-1,1+x)$; for $x=s$ it is $(0,t-1,t-1,s)$. These are precisely the partial-side rules, including the final corner. A particular marked tetra-side tuple $(a,b,c,d)$ contributes zero for consecutive zero sides; otherwise rotate it one place if needed so $a,c>0$. This rotation merely transports the given mark, with a known inverse.

After $j$ complete all-hexagon strips of this same designated side, put $E=(j-b)_++(j-d)_+$. The four current sides are
$$
(A,B,C,D)=(a+j-E,(b-j)_+,c-E,(d-j)_+).
$$
Require $A,C>0$. Indeed when either side first becomes zero, one of its neighbors has already collapsed, so no two-pentagon patch can remain. Conversely $A,C>0$ at the final step guarantees positivity at every earlier step: $a+j-E$ is concave and $c-E$ is nonincreasing. The identity follows from the four hexagonal strips in Graves–McLoud-Mann, Lemma 2.3. They increase $a$ by one minus the number of zero neighboring sides, decrease $c$ by the number of such sides, and decrease each positive neighbor by one. The transformations are reversible on permissible marked fillings. [Graves–McLoud-Mann](https://amc-journal.eu/index.php/amc/article/download/231/170) · [Van Cleemput, §§5.3.3 and 5.3.5.1–5.3.5.5](https://biblio.ugent.be/publication/3052922/file/4336115.pdf).

Write $y$ for the number of hexagons preceding the first pentagon on the designated side. Use the following disjoint cases, which restate the partial-side rules of the same sources. For ordinary rows, contribute one if the resulting five-tuple is nonnegative and passes all five inequalities above.

| Conditions | Remaining five-tuple or terminal |
| --- | --- |
| $D>0,\ 0\le y<A$ | $(A-1-y,B,C,D-1,1+y)$ |
| $D=0,\ 0<y<A$ | $(A-1-y,B,C-1,0,y)$ |
| $D>0,\ B>0,\ y=A$ | $(0,B-1,C,D-1,A)$ |
| $D=0,\ B>0,\ y=A$ | $(0,B-1,C-1,0,A-1)$ |
| $B=D=0,\ A=C,\ y=0$ | the unique straight chain capped by two pentagons |

When $B=0$ an end pentagon at $y=A$ would make a straight chain with the other end also pentagonal, already counted at $y=0$. If $D=0$ placing a pentagon at $y=0$ likewise forces this chain. Thus the table counts each filling exactly once, without overlooking nonlinear fillings of alternating-zero four-sided words: these remain in the ordinary $0<y<A$ row. All five parameters $n,h,x,j,y$ have been specified by the marked filling, and the inverses of the stated moves construct exactly one filling from every valid tuple. The companion program sums the resulting integer polyhedra exactly.

## A reflection

For later use consider a four-sided boundary $(a,b,b,a)$, $a,b>0$, with the reflection fixing the corner between its two $a$ sides and the opposite corner. Its number of reflection-fixed two-pentagon fillings is
$$
2\min(a,b).
$$
Examine the union of the two $a$ sides, which meet at a single corner face. If this union is all hexagons, strip first one side and then the surviving portion of its partner. The new boundary is $(a,b-1,b-1,a)$ (the second strip also applies to a remaining side of length zero when $a=1$). The union is symmetric, so this change preserves the fixed-filling question. When $b=1$ the two consecutive zeros prohibit this branch.

If the common corner face is pentagonal, removing it leaves $(a-1,b,b,a-1,1)$, whose one-pentagon inequalities are equivalent to $b\le a$. Its unique marked filling extends the forced symmetry. If the common corner is hexagonal but a pentagon occurs in the union, it and its reflected mate are at some equal offset $y$, $1\le y\le a$, along the two sides measured from the common corner. Strip the $y$ hexagons and first pentagon from the first arm. The other arm now starts one face past the common corner; traversing it in the opposite direction requires offset $y-1$. For $y<a$ the remaining hexagonal word is $(a-1-y,b,b,a-1-y,y,y)$. For $y=a$ the end rules give $(0,b-1,b-1,0,a-1,a-1)$. For either shape closure of the six hexagonal-lattice directions is equivalent to $y=b$. Conversely the closed hexagonal filling and the symmetrically removed pair of arms reconstruct one fixed patch, since the symmetry of the specified subcomplex extends uniquely across that flat filling. Thus whenever $1\le b\le a$ there are two branches in addition to the possible all-hexagon strip. Iterating proves the formula.

Return to the original triangle. For its specified boundary reflection, use the fixed side and remove complete hexagon strips as before, until the first strip containing a pentagon. The two neighbors have equal length $t>0$. Number the $s+1$ faces of this side from $0$ to $s$, where reflection acts by $i\mapsto s-i$. If these positions contain pentagons $i_1<\cdots<i_k$, removing the whole side leaves the consecutive side lengths
$$
(i_1, i_2-i_1-1,\ldots,i_k-i_{k-1}-1,s-i_k,t-1,t-1).
$$
This follows by repeated partial-side moves at successively measured offsets, then the complete final hexagon strip, or the last-corner rule when $i_k=s$. In particular adjacent pentagons give a zero coordinate, and a terminal pentagon at either end retains the corresponding zero. The specified removed strip and its ordered attachments are symmetric exactly for a reflection-invariant set of positions. To extend the reflection it remains to count fixed fillings of the displayed boundary.

* One central pentagon is possible for $s=2w$. The remaining kite contributes $2\min(w,t-1)$, including zero when the four-tuple has adjacent zeros.
* For a reflected pair at $y,s-y$ with $0\le y<s-y$, take the unique five-sided filling if $(y,s-2y-1,y,t-1,t-1)$ satisfies the inequalities. Its boundary reflection extends by marked uniqueness.
* Three pentagons require $s=2w$ and the positions $y,w,2w-y$ with $0\le y<w$. The six sides are $(y,w-y-1,w-y-1,y,t-1,t-1)$. They close exactly when $y=w-t$, so this contributes one if $1\le t\le w$, and zero otherwise.

This gives $R_e(n)$ after subtracting the previous side parameter, with the same reflection inherited through the surrounding hexagonal ring.

## Rotations and evaluation

For equal sides, a nontrivial $120^\circ$ boundary rotation acts transitively on the three pentagons: it cannot fix a pentagonal face because its induced permutation there would be an orientation-preserving permutation of order dividing both three and five, hence the identity. Fixing an oriented edge fixes the whole connected plane map. At least one pentagon is on the canonical rim, so all three lie there, at positions $r,r+n,r+2n$ around its $3n$ distinct first-shell faces, for a unique $0\le r<n$ measured from a specified corner. For $1\le r<n$, no pentagon is a corner face. Remove the rim. Between each two of the six events (three corners and three pentagons), each ordinary rim hexagon contributes one three to the inner word. At each event it contributes one break-edge: such a face has either three exterior edges and is hexagonal, or two exterior edges and is pentagonal; after its two radial edges there is just one inner edge. The ordinary faces each have two inner edges. Thus the ordered flat remainder has sides $(r-1,n-r-1)$ repeated three times. It closes, including the singleton case when $n=2,r=1$, and the unique filling extends the rotation. For $r=0$ remove just the three corner pentagons. When $n\ge2$ the three corner operations shorten their neighboring sides by one and introduce a side of length one at each cut. The flat boundary $(n-2,1)$ repeated three times again closes and reconstructs. For $n=1$ the three adjacent corner pentagons give the unique rooted patch (also obtained from the identity enumeration). Each of the two rotations consequently has exactly $n$ canonical fixed fillings. For unequal sides no nonidentity rotation preserves the template.

The fixed directed template has symmetry group $D_3$ for equal sides and order two for unequal sides. Let $M_e,R_e$ now also denote the series of the respective canonical fixed counts and put $A=(1-t)^4(1+t+t^2)$, $B=(1-t)^2(1+t)^2(1+t+t^2)$. Exact summation gives
$$
M_0=\frac{t(t^4+2t^3+6t^2+2t+1)}{A},\quad
M_1=\frac{t(t^3+5t^2+3t+3)}{A},\quad
R_0=\frac{t(2t^5+3t^4+4t^3+4t^2+4t+1)}{B},\quad
R_1=\frac{t(5t^3+7t^2+5t+1)}{B}.
$$
An exact, reproducible polyhedral calculation is supplied in `series.py` and `burnside.py`. Run `uv run --no-project --with sympy --with PyNormaliz burnside.py`. The former encodes the disjoint identity rows above as affine integer inequalities; the latter encodes the three reflection rows, counts each lattice point with weight $t^n$ using Normaliz’s inhomogeneous Hilbert series, multiplies by $1-t$ to retain canonical patches, and checks the rational identities. The inputs are the displayed strip rules and inequalities, with no initial table used. Burnside’s lemma yields $(M_0+3R_0+2t/(1-t)^2)/6$ and $(M_1+R_1)/2$, proving both formulas. [Normaliz](https://www.normaliz.uni-osnabrueck.de/).
