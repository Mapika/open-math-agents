# An exact check of the first nonintegral term of Somos-k

For each order $k$, start with $a_0=\cdots=a_{k-1}=1$ and use
$$
a_n a_{n-k}=\sum_{j=1}^{\lfloor k/2\rfloor}a_{n-j}a_{n-k+j}.
$$
Let $N(k)$ be its first nonintegral index. Hanna conjectured that $N(k)$ is always $2k$ or $2k+1$ for $k\ge8$. Hernandez Juan proved existence for every such order and checked the two possibilities directly through 8191. The calculation here tests these two indices in linear time and memory per order, using the first-block identity from his §§2.1 and 2.6. [A030127](https://oeis.org/A030127) · [A101591](https://oeis.org/A101591) · [Hernandez Juan](https://hexagonmath.org/pdf/2611.00597v1).

Every one of the 999,993 orders $8\le k\le1{,}000{,}000$ first fails at one of the two proposed indices. The first nonintegral term occurs at $2k$ in 999,915 cases and at $2k+1$ in 78. Of the delayed orders, 49 are at most 8191 and 29 are above that earlier cutoff. The largest delayed order in this interval is 614323. The full ordered list and second-numerator residues are in `results.txt`. The first 48 delayed orders agree with the A101591 b-file ending at 6289. This finite result leaves larger orders open.

## Computing the first block

Write $m=\lfloor k/2\rfloor$, $e=k-2m$, $\ell=m+e$, $A=m-1$, and $c_t=a_{k+t}-1$ for $0\le t<k$. The divisor in every step of this block is an initial one. Thus all these entries are integers, and the block can be computed in any residue ring.

Expanding the products in the defining recurrence gives $c_t=A+\sum_{u<t} c_u$ for $t<\ell$, hence $c_t=A2^t$ there. After this point set $t=\ell+s$, $v=2s+e$, with $0\le s<m$. Juan's formulas (2.2)–(2.5) give
$$
c_t=A+\sum_{u<t}c_u+\boldsymbol 1_{e=0}c_s+A H_s,
\qquad H_s=\sum_{i=0}^{s} 2^i c_{v-i}.
$$
Indeed each product in his convolution has first factor $c_i=A2^i$ since $i\le s<m$. When $e=0$ the two equal central factors in the original sum account for the extra linear term $c_s$.

Initially $H_0=c_e$. For $s\ge1$, a shift of the summation by two gives
$$
H_s=4H_{s-1}+c_v+2c_{v-1}-2^{s+1}c_{s+e-1}
    =4H_{s-1}+c_v+2c_{v-1}-A2^v .
$$
The last equality uses $s+e-1<\ell$. Both $v$ and $v-1$ have already been generated because $v<t$; the term with $v-1$ occurs only when $s\ge1$. The correction $A2^v$ starts at $A2^e$ and quadruples. This gives $c_t$ with a fixed number of modular operations per term. No division is used within the first block.

## The two divisibility tests

At $n=2k$ the denominator is $a_k=m$. Evaluate its literal $m$-product numerator modulo $m$. If the residue is nonzero then $N(k)=2k$. Otherwise evaluate the first block again modulo $q=2m-1=a_{k+1}$. Since $2m\equiv1\pmod q$, doubling the first numerator in this second ring gives the residue of the exact quotient $a_{2k}$. Insert that residue into the original numerator at $2k+1$. Its nonzero residue certifies $N(k)=2k+1$; a zero residue would disprove the two-position assertion for this $k$ and is reported explicitly.

The verifier accepts $k\le10^6$. At either modulus every unreduced lifted $1+c_i$ is at most $q\le10^6$. Each numerator is at most $\lfloor k/2\rfloor q^2\le5\cdot10^{17}$, below $2^{64}$. The even-order central summand is included once. The convolution update adds $q$ before subtracting a residue, avoiding unsigned underflow. Intermediate products and the sum of products use 64-bit unsigned arithmetic, and residue storage uses 32 bits. Each order is independent; parallelism only distributes whole orders and the output is ordered by $k$.

Reproduce the complete table with a C++17 compiler, optionally enabling OpenMP. Each delayed line records the order and the nonzero residue of the second numerator modulo $2m-1$. Add `--all-residues` to print the first residue for every order as well. For a direct check, the supplied Python program computes every product in the defining recurrence afresh and compares exact residues of the first and, when appropriate, second numerators.

```sh
c++ -std=c++17 -O3 -fopenmp verify.cpp -o verify
OMP_NUM_THREADS=8 ./verify 8 1000000 > results.txt
python3 overlap.py ./verify 512
```
