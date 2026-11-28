# Common exceptions to three conjectures of Zhi-Wei Sun on sums of two squares

28 November 2026 · The unsolved project

Let `C(j) = binom(2j,j)/(j+1)` be the Catalan numbers. Form a single set of allowed shifts
$$
  S=\bigcup_{j\ge0}\left\{C(j),\binom{2j}{j},\binom{2j+1}{j}\right\}.
$$
Let $E(X)$ count the integers $2\le n\le X$ that cannot be written as $a^2+b^2+u+v$ with $a,b\ge0$ integers and $u,v\in S$.

**Theorem.** For every $\varepsilon>0$ and all sufficiently large real $X$, $E(X)\ge X^{1-\varepsilon}$. In particular, the *same* infinitely many integers are exceptions to all three of Sun’s conjectures, even if the two shifts may come from different sequences.

Sun posed the three questions together in 2018. Explicit counterexamples precede this note. NiuVector supplies a 1,149-digit Catalan example and a 17-digit central-binomial example. DCLXAI supplies an adjacent-binomial example at 800,322,180. The claim here concerns the number of simultaneous exceptions. [Sun’s question](https://mathoverflow.net/questions/301581) · [NiuVector, Catalan certificate](https://github.com/NiuVector/A303543-Counterexample) · [NiuVector, central-binomial certificate](https://github.com/NiuVector/A303540-Counterexample) · [DCLXAI, adjacent-binomial certificate](https://github.com/DCLXAI/a303639-counterexample)

## Two divisibility estimates

Each shift at index $j$ is a positive integer multiple of $C(j)$. The three multipliers are $1,j+1,2j+1$. We can therefore estimate exceptional indices for all three sequences using only the Catalan numbers.

Write $s_2(m)$ for the number of ones in the binary expansion of $m$. Legendre’s factorial formula gives
$$
 v_2(C(j))=s_2(j)-v_2(j+1)=s_2(j+1)-1.
$$
The second identity follows by adding one to the binary expansion of $j$. Thus among $0\le j\le I$ there are $O((\log I)^2)$ indices for which $4\nmid C(j)$. Indeed $j+1$ then has at most two ones among $O(\log I)$ bit positions. This includes $j=0$.

For an odd prime $p$, put $B_p(I)=\#\{0\le j\le I:p^2\nmid C(j)\}$. For every fixed $A>0$, uniformly in the odd primes $p\le(\log I)^4$, we claim
$$
             B_p(I)\ll_A I/(\log I)^A.                       \tag{1}
$$
Here and below the estimates are for sufficiently large $I$. To prove (1), put $d=\lfloor\log_p(I+1)\rfloor$ and $s=\lfloor d/2\rfloor$. Split the $d$ lowest base-$p$ digits into $s$ disjoint adjacent pairs, starting at the units digit. Count a pair as a success if its lower digit differs from $p-1$ and its upper digit is at least $(p+1)/2$.

By Kummer’s theorem $v_p\binom{2j}{j}$ counts the outgoing carries when doubling $j$ in base $p$. If $t=v_p(j+1)$, the $t$ trailing digits equal to $p-1$ already give $t$ carries. Each successful pair supplies another carry at its upper digit. Its lower digit, which differs from $p-1$, ensures that this upper digit lies beyond the trailing string. Distinct successful pairs contribute distinct additional carries. Consequently two successes imply $p^2\mid C(j)$, including when a carry enters the pair from below. [Kummer’s theorem and Catalan valuations](https://www.isibang.ac.in/~sury/catalanjis.pdf)

On each complete block of $p^d$ consecutive indices starting at a multiple of $p^d$, the low digits run uniformly through all words. Successes in the disjoint pairs are independent with probability $\theta=(p-1)^2/(2p^2)\ge 2/9$. For $s\ge1$ the fraction with fewer than two successes is at most
$$
 (1-\theta)^s+s\theta(1-\theta)^{s-1}\le (1+s)(7/9)^{s-1}.
$$
Cover $[0,I]$ by complete blocks, filling the last block if necessary. Since $p^d\le I+1$, their total length is at most $2(I+1)$. Throughout our prime range $s\gg\log I/\log\log I$, while $s\ll\log I$. This proves (1) with a constant independent of $p$. Alter and Kubota analyzed the prime-power structure of Catalan numbers. Luca and Stănică used Kummer digit counts with varying primes and controlled the Catalan denominator in their work on Euler’s function. The uniformity in this estimate allows the primes in the construction below to vary with $I$. [Alter and Kubota](https://doi.org/10.1016/0097-3165(73)90072-1) · [Luca and Stănică, §§3.4–3.5](https://faculty.nps.edu/pstanica/research/PhiCatalanJNT.pdf)

## Covering all pairs of shifts

Choose a large integer cutoff $I$. Write $S_I$ for all shifts of index at most $I$, counting a repeated value once. Thus $|S_I|\le3(I+1)$. Let $D=\{u\in S_I:4\nmid u\}$. The binary estimate gives $|D|=O((\log I)^2)$.

Start with $n\equiv3\pmod 4$. Whenever both shifts are divisible by four, $n-u-v\equiv3\pmod4$, which excludes a sum of two squares. For each $u\in D$ choose a different prime $p_u\equiv3\pmod4$ with $p_u\le(\log I)^4$, and impose
$$
                  n\equiv u+p_u\pmod{p_u^2}.
$$
There are enough primes by the prime number theorem in the fixed progression $3\pmod4$. If $p_u^2\mid v$, then $n-u-v\equiv p_u\pmod{p_u^2}$. This also excludes a sum of two squares. Indeed if an inert prime $p\equiv3\pmod4$ divides $a^2+b^2$, it divides both $a$ and $b$, since $-1$ is a quadratic nonresidue modulo $p$. Hence $p^2\mid a^2+b^2$. [Prime number theorem in arithmetic progressions](https://kskedlaya.org/ant/chap-primes-in-ap.html)

For a fixed $u\in D$, at most $3B_{p_u}(I)$ choices of $v\in S_I$ remain. Attach a distinct new prime $q_{u,v}\equiv3\pmod4$ to each ordered pair with $u\in D$ and $p_u^2\nmid v$. Equation (1) with $A=5$ shows there are $O(I/(\log I)^3)$ such pairs. Choose their primes with $I<q_{u,v}\le I^2$, again by the prime number theorem modulo four, and impose
$$
                 n\equiv u+v+q_{u,v}\pmod{q_{u,v}^2}.
$$
The remainder is then divisible by $q_{u,v}$ exactly once. A pair with both shifts in $D$ can receive two constraints in opposite orders, which are compatible because their primes are distinct. Symmetry covers pairs presented with the exceptional shift in second position.

The Chinese remainder theorem gives one residue class modulo the product $M$ of 4 and all the chosen prime squares. From the bounds on their sizes and numbers,
$$
 \log M=O\!\left((\log I)^2\log\log I + I/(\log I)^2\right)=o(I).
$$
Every integer in this class avoids all representations using shifts in $S_I$. The residue class is allowed to change with $I$.

## Removing the cutoff

Given large $X$, take $I=\lceil\log_2 X\rceil+2$. Since $C(2)=2$ and $C(j+1)/C(j)=(4j+2)/(j+2)\ge2$ for $j\ge1$, we have $C(j)\ge2^{j-1}$ for $j\ge1$. Thus every shift of index greater than $I$ exceeds $X$. In particular no index omitted above can occur in a representation of $n\le X$, even if its square terms vanish.

The chosen class contributes at least $X/M-2$ integers in $[2,X]$. Since $\log M=o(I)=o(\log X)$, for each fixed $\varepsilon>0$ this count exceeds $X^{1-\varepsilon}$ for all sufficiently large $X$. This proves the theorem.

## Verification scope

This is a written asymptotic proof. The explicit certificates linked above establish earlier individual exceptions. The argument here does not use those computations. A positive lower bound for the natural density does not follow from the stated estimate.
