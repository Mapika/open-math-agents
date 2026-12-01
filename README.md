# Initial prime-power sums with at most 1,000 terms

**Status: PARTIAL.** Write $S(n,k)=p_1^k+\cdots+p_n^k$, where $p_1=2$ and subsequent primes occur in increasing order. For $1\le n,m\le 1000$ and **arbitrary positive exponents** $k,l$, the only value represented by distinct pairs is 160. Jon Perry recorded both representations in his original 2002 conjecture. The conjecture allows arbitrarily long prefixes. [OEIS A076614](https://oeis.org/A076614)

For the same length, strict increase in the exponent gives uniqueness. For different lengths it suffices to compare the possible residues of their sums. Take
$$
  M=24332661675046528255685343795412383255600,
  \qquad L=2520 .
$$
For each of the first thousand primes $p$, direct modular exponentiation verifies $p^{4+L}\equiv p^4\pmod M$. Multiplication by $p^{k-4}$ extends the congruence to every $k\ge4$, including primes that divide the modulus. Thus the residues of $S(n,k)$ over the exponents 4 through 2523 inclusive give its entire residue set for $k\ge4$. Intersecting these sets between different lengths leaves exactly three pairs.
$$
 (1,513),\quad(2,794),\quad(3,723).
$$

For these pairs use $M'=25929719679827540828160$ and period 12288. The required basewise congruence now holds starting at exponent 14. The check includes exponents 4 through 13 individually, followed by one complete period. Each of the three intersections is empty modulo $M'$.

If either exponent is at most 3, the common sum is at most $B=\sum_{i=1}^{1000}p_i^3=112097367507095$. Every contributing exponent $k$ satisfies $2^k\le B$. Enumerating the prime-prefix sums up to $B$ for each such exponent gives only $S(11,1)=160=S(3,3)$.

Run `python3 prefixes.py` from this directory. The standard-library program derives the primes by trial division, checks both periods, compares the full residue sets, and enumerates the final bounded cases. This is a reproducible finite computation accompanying the argument. Its status is separate from the [registered Lean root](https://lefttosolve.com/p/oeis-a076614). The [existing modular reduction](https://github.com/lefttosolve2/open-math-agents/pull/25229) orders the two lengths and exponents and constrains their length residues by parity.

## Independent bound on the common sum

The program `values.cpp` checks all representations with common value at most $10^{18}$ and any prefix length. For exponent $k\ge 2$ it generates the increasing sums for the first primes until the next term exceeds the bound, then sorts all the resulting records. For exponent 1 it streams the primes from a segmented sieve and compares the running sum against that sorted list. Exponents with $2^k>10^{18}$ cannot contribute. Compile with `g++ -std=c++17 -O3 values.cpp -o /tmp/a076614-values`, then run `/tmp/a076614-values`.

The sweep found 262,283 higher-power prefixes and 308,313,171 ordinary prime-prefix sums within the bound. The last ordinary sum was 999,999,995,024,982,694, followed by prime 6,649,205,951. The sole collision was Perry's 160.

## Independent review

An independent internal reviewer ran both searches and wrote a second checker. The separate implementation checked the modular periods for units and nonunits, sorted the residue vectors, and independently sieved and summed primes through the first excluded linear prefix. It reproduced the sole collision in each stated range. The last included linear prefix sums to 999999995024982694 and the next prime is 6649205951. A direct enumeration also reproduced Sean Irvine's 1,000-row OEIS benchmark. Run the independent checker with Python and NumPy as follows.

```sh
python review.py prefixes
python review.py values
```
