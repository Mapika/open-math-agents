# All simultaneous square XORs for 64-bit indices

For a positive integer $k$ let $D_+(k)$ and $D_-(k)$ be the XORs of $k^2$ with $(k+1)^2$ and $(k-1)^2$, respectively. We enumerate the positive exceptions to Ratushnyak's known family $k=t(t-2)/2$, $t=4,8,16,\ldots$, for $1\le k<2^{64}$. Each line of [exceptions.txt](exceptions.txt) gives $k$, then the positive square roots of $D_+(k),D_-(k)$ in that order. The zero term in the [original A224242](https://oeis.org/A224242) is handled separately. The original entry lists six positive exceptions and its C loop tests indices below $2^{32}-1$.

For any positive hit, write $r$ for the smaller of its two roots. With $B=2^{66}$, the distance between the outside squares $(k-1)^2$ and $(k+1)^2$ is $4k<B$. At least one adjacent pair of the three squares lies in the same block $[iB,(i+1)B)$, so its XOR is below $B$. Thus $r<2^{33}$. Both roots are odd. We need only enumerate $r=2j+1$ with $0\le j<2^{32}$. More generally the argument requires $O(\sqrt X)$ inverse queries through $k\le X$. In conjunction with the one-sided uniqueness theorem and the fact that the central index is even, this gives $O(\sqrt X)$ simultaneous hits through $X$.

The inverse used here is [Squee451's one-sided bijection](https://github.com/lefttosolve2/open-math-agents/pull/61561). Put $z=j(j+1)$ so that $(2j+1)^2=4z+1$. There is a unique signed integer $x$ with
$$
x=z-2(x^2\mathbin{\rm AND}z).
$$
In the notation of that proof, if $x\ge0$, the one-sided index is $2x$, and if $x<0$ it is $-2x-1$. Every positive simultaneous center is a multiple of four by reduction modulo 8. Thus the only possible center for this root is $k=2|x|$. The root occurs on the forward side for $x\ge0$ and on the backward side for $x<0$.

For reproducibility, [enumerate.cpp](enumerate.cpp) iterates the right-hand side modulo $2^{64}$ until it is unchanged. Arguments equal modulo $2^h$ have squares equal modulo $2^h$ and multiplication of the AND result by two gains one bit of precision. The iteration therefore stabilizes within 65 steps. Since $z<2^{64}$, the mask $m=x^2\mathbin{\rm AND}z$ depends only on the stored 64-bit residue. The true signed fixed point is $(z-m)-m$. These two summands are separately stored as unsigned integers, and comparing them determines its true sign and magnitude even when $|x|\ge 2^{63}$.

The scan discards $|x|\ge2^{63}$ and $x=0$. The other centers are even, at most $2^{64}-2$, so all three actual squares fit in unsigned 128-bit integers. Every primary root is checked by exact integer squaring. To test the second XOR we use a floating-point square root as a starting guess and adjust it in both directions using 128-bit integer products, then verify exact equality. Finally a hit is in the known family precisely when $2k=t(t-2)$ for its exact power-of-two divisor $t=k\mathbin{\rm AND}(-k)$, with $t\ge2$. The set in the program removes duplication when both roots are in the scan.

Compile with `g++ -O3 -std=c++17 enumerate.cpp -o enumerate` on GCC with 128-bit integer support. Running `./enumerate` scans the full range. Optional integer arguments select a half-open interval of $j$ for independent or parallel replay. The table verifies a finite interval of the conjecture.
