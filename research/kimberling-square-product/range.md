# The last zero and last one through a trillion

Clark Kimberling’s ordered triple count $a(n)$ has last zero $1722$ and last one $1482$ over $0\le n\le2^{40}=1\,099\,511\,627\,776$. Every input $20000\le n\le2^{40}$ even admits two representations with the same odd prime as middle coordinate. This verifies a finite range of the two sharp last-occurrence conjectures in the [source entry](https://oeis.org/A393710).

The certificate is based on a local sufficient condition. If $p$ is an odd prime, $2p^2\le n$, and $n$ is a nonzero square modulo $p$, choose its two distinct roots $1\le r,p-r<p$. Each root $x$ gives a different triple $(x,p,(n-x^2)/p)$ with $x<p<(n-x^2)/p$.

For $n<20000$, enumerate $y\ge2$ with $y^2<n$ and $1\le x<y$ with $x^2<n-y^2$. Each divisibility $y\mid n-x^2$ contributes one solution. Stop once two have been found. This enumeration records the two last occurrences.

For the remaining inputs, the prime test suffices with primes at most $1097$. To verify exhaustive coverage, form all residues modulo $P=3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19=4\,849\,845$ that are zero or quadratic nonresidues at every listed prime. These $90\,720$ residues are obtained by lifting each surviving residue through all classes at the next prime. All these primes satisfy $2p^2\le20000$.

For each representative $c$, inspect $n=c+Pt$ up to the endpoint. Test 64 consecutive $t$ at once: for each prime $23\le p\le97$ and each initial residue $a$, bit $j$ of the mask is 1 exactly when $a+Pj$ is zero or a nonsquare modulo $p$. Intersect the masks with $a\equiv c+64Pl\pmod p$, for block index $l$. These primes are also valid throughout the interval. Test the remaining integers against every prime $101\le p\le1097$ with $2p^2\le n$. The exhaustive program found zero survivors in $[20000,2^{40}]$. Its optional smaller endpoints use identical inclusive bounds. [C++20 verifier](verify.cpp)
