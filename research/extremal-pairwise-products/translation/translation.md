# The exact integer maxima for seven-point product orders

A positive integer $M$ realizes every strict order of the 28 products $x_i x_j$ ($1\le i\le j\le 7$) of seven strictly decreasing positive reals by seven strictly decreasing positive integers with largest entry **exactly** $M$ if and only if $M\ge145$.

Schoenfield proposed fixed-maximum universality with a particular maximum for each tuple size and reported exhaustive verification through six points. The earlier seven-point certificate establishes the prescribed maximum 145. The result here determines the entire set of permitted maxima at size seven. Conder, Marshall and Slinko counted 107498 additively representable strict orders of the 2-multisets of seven ordered symbols. Taking logarithms and exponentials identifies those orders with the present real product orders, including squares. [Schoenfield, A259762](https://oeis.org/A259762) · [Schoenfield, A237749](https://oeis.org/A237749) · [earlier seven-point certificate](https://github.com/Mapika/open-math-agents/blob/4902b458d11546a17e142922e1b46bbba6f8489c/research/extremal-pairwise-products/seven.md) · [Conder, Marshall and Slinko, §4.5, p. 23](https://www.math.auckland.ac.nz/~conder/preprints/multisetorderings.pdf).

**Lower bound.** Consider the strict order obtained by taking $x_7=1$ and $x_i=2^{3^{6-i}}$ for $1\le i\le6$. All products are distinct by base-three expansion of their exponents, and $x_i x_7>x_{i+1}^2$ for $1\le i\le6$. Any integer realization with bottom $b$ must therefore reach at least the sixth iterate of $v\mapsto\lfloor v^2/b\rfloor+1$ starting at $v=b$. This map is increasing on positive integers $v\ge b$. The minimum of the sixth iterate over $1\le b\le145$ is 145, as the checker also verifies. A larger $b$ already forces the top above 145.

**Translation intervals.** Let $x$ be a positive decreasing integer tuple with largest entry $K$. Write $P_{ij}=x_ix_j$ and $S_{ij}=x_i+x_j$. Number its pairs in order of increasing product. For consecutive pairs $u,v$, the product gap after adding the real number $t$ to every entry is
$$
(P_v-P_u)+t(S_v-S_u).
$$
When $S_u>S_v$, strictness holds throughout $0\le t\le d$ provided
$$
d\le\left\lfloor\frac{P_v-P_u-1}{S_u-S_v}\right\rfloor .
$$
Other consecutive pairs impose no upper bound. Transitivity then preserves the complete ordering on the closed real interval of maxima $[K,K+d]$.

**Certificate.** For each of 107498 distinct orders, the supplied tuples cover the entire real interval $[145,290]$ by consecutive closed translation intervals. Set $K=145$ at the start of each group. Read the other six coordinates of the next tuple, check its order, and take $d$ to be the largest integer from 0 through $290-K$ allowed by the displayed bounds. The checker requires $d>0$ and uses $K+d$ as the next top. It checks that each group ends at 290. In total there are 948529 intervals. The independent count of real types proves that these groups exhaust all orders.

**All larger integer maxima.** For any integer $M\ge145$, double an integer $q$ starting at 1 while $290q<M$. Then $M/q\in[145,290]$. Fix the requested order, and choose one of its certified intervals $[K,K+d]$ containing $M/q$. Translating its tuple $x$ by $t=M/q-K$ preserves the order. Multiplying by $q$ gives the tuple with entries $qx_i+(M-qK)$, all positive integers, and largest entry $M$. This argument uses strict order throughout each real interval, including shared endpoints.

Run `python3 check_translation.py` with `translation-witnesses.xz` in the same directory. The decompressed file stores the 107498 groups consecutively. Each group begins with an unsigned byte giving its number of tuples and then stores six unsigned little-endian 16-bit coordinates per tuple, after the implicitly reconstructed top.
