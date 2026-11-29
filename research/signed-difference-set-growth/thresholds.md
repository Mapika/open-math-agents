# The order of signs at nearby spacings

For a permutation of the values 0 to m, let a spacing d have sign + or − when the position comparisons from i to i+d have that sign for every possible i. Its **defect** is the nonnegative integer m−d. Thus a positive sign at defect h means that for any nonnegative i,j with i+j=h the position of the value i is less than the position of the value m−j. The reverse strict inequality holds for a negative sign.

**Three-defect restriction.** Suppose $0\le a<b<c<m$ are defects of single-sign spacings. If a and c have one sign and b has the opposite sign, then
$$
 c>a+b+\gcd(b-a,c-b).
$$

Reverse the order of the permutation if necessary, so a and c have sign +. Write $u=b-a$, $v=c-b$, $g=\gcd(u,v)$ and $D=u+v$. Suppose $v-g\le a$. Consider the left indices $i=0,g,2g,\ldots,D-g$. We realize the rotation $i\mapsto i+u\pmod D$ by two steps, each strictly increasing the permutation position.

* If $i<v$, then $i\le v-g\le a$. Put $j=a-i$. Go from i to $m-j$ using positive defect a, and from $m-j$ to $b-j=i+u$ using negative defect b. Both indices of the latter comparison are valid because $0\le j\le a<b$.
* If $i\ge v$, put $j=c-i$. Here $0\le j\le c-v=b$, since $i\le D-g<c$. Go from i to $m-j$ using positive defect c, and from $m-j$ to $b-j=i-v$ using negative defect b.

The resulting indices $i+u$ and $i-v$ are the specified representatives of the same rotation. Iteration returns to the initial index, contradicting strict increase. Thus $v-g>a$, which is the claimed inequality.

**Consequence for growth.** In any fixed dyadic interval $2^j\le h<2^{j+1}$, the signs at the pure spacings, listed by increasing defect, have at most one change. Any alternating triple in that interval would have $c<2^{j+1}\le a+b$, contradicting the restriction. For a fixed support, a block of $k$ marks therefore has at most $2(k+1)$ possible sign strings. The sign at defect zero has at most two possibilities. There are $O(\log m)$ nonempty dyadic intervals, so the number of signings of a single support is $2^{O((\log m)^2)}$. The proof also gives this bound by the product of $2(2^j+1)$ over the dyadic intervals.

Combine this with the support description, the constructive lower bound, and [Backelin’s count of numerical semigroups by Frobenius number](https://doi.org/10.7146/math.scand.a-12304) from the [main proof](proof.md). If A(n) is [Tian’s count](https://oeis.org/A343419) and $m=n-1$, then
$$
 \log_2 A(n)=\tfrac12 n+O((\log n)^2).
$$
This determines the exponential growth constant and improves the error term in the original argument. The adjacent-size conjecture remains open here.
