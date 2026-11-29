# No additional Carmichael-sequence terms through exponent one million

Let \(K>2\), let \(m=\lambda(K)\), and let \(a\) be the least positive unit of order \(m\) modulo \(K\). The sequence A334133 requires the greatest prime factor of \(a^m-1\) to equal the greatest prime factor of \(m+1\). [Ordowski’s OEIS entry](https://oeis.org/A334133) · [Definition of the least maximal-order unit](https://oeis.org/A111076).

**Theorem.** No modulus satisfying this condition has \(345600\le \lambda(K)\le 1000000\). Together with the exact classification at smaller exponents in the companion note, this verifies the 34 listed terms for every modulus with Carmichael exponent at most one million.

For \(a=2\), Schinzel’s greatest-prime-factor bound already excludes every exponent in this interval. Consider \(a\ge3\). For every \(d\mid m\), \(d>2\), Bang–Zsigmondy provides a prime \(r\) at which \(a\) has order \(d\). Different divisors require distinct primes. The defining equality therefore requires an assignment of distinct primes \(r\le m+1\) to all such \(d\), with \(d\mid r-1\). Since \(-1\) has order two modulo \(K\), only even \(m\) occur. Over the 327201 even exponents in the interval the accompanying verifier checks that exactly three allow such an assignment:
\[
345600,\quad 600600,\quad 909216.
\]
For each excluded exponent it checks a set of divisors and enumerates its complete prime neighborhood, which has smaller cardinality. At each survivor it checks an actual assignment. [Schinzel](https://doi.org/10.1017/S0305004100040561) · [Roitman’s account of Bang–Zsigmondy](https://doi.org/10.1090/S0002-9939-97-03981-6).

At each of the three surviving exponents, \(p=m+1\) is prime. It is the unique possible primitive prime at order \(m\), since any such prime is at least \(m+1\) and is 1 modulo \(m\). Feit’s large Zsigmondy prime theorem requires either a primitive prime strictly larger than \(m+1\) or one whose square divides \(a^m-1\). The exceptional pairs for \(a\ge3\) have exponent at most six. Hence the sequence condition requires
\[
a^m\equiv1\pmod{(m+1)^2}.
\]
For each of these three values of \(m\), direct modular exponentiation rules this congruence out for every \(2\le a\le1000\). It remains to prove that this interval contains the least unit of maximal order for *every* modulus \(K\) with \(\lambda(K)=m\). [Feit, §5, Theorem 5C](https://publi.math.unideb.hu/paper/3792/download/10_5486_PMD_1987_34_3-4_12.pdf) · [Roitman, Theorem 6](https://doi.org/10.1090/S0002-9939-97-03981-6).

## A common small base for each combination of prime powers

Let \(R_m\) be the primes \(r\) for which \(r-1\mid m\). Every possible \(K\) has all its prime divisors in \(R_m\). Set
\[
U_m=\left\{b\in[2,1000]\cap\mathbb Z:\gcd\!\Bigl(b,\prod_{r\in R_m} r\Bigr)=1\right\}.
\]
Every element of \(U_m\) is a unit at every such \(K\).

For each prime \(\ell\mid m\), write \(\ell^v\parallel m\). For each \(r\in R_m\), list the least prime power \(z=r^e\), if one exists, with
\[
 \lambda(z)\mid m,\qquad \ell^v\mid\lambda(z).
\]
These are finitely many choices for \(\ell\). The usual prime-power formulas give them directly. If \(\lambda(K)=m\), the least common multiple of the exponents of its prime-power components is \(m\). At least one such component thus supplies \(\ell^v\). Its corresponding least power \(z\) divides \(K\).

For each possible pair \((\ell,z)\), form the subset
\[
 S_{\ell,z}=\{b\in U_m:b^{m/\ell}\not\equiv 1\pmod z\}.
\]
The verifier establishes that for *every* choice of one \(z=z_\ell\) per prime \(\ell\mid m\), the intersection of the selected sets \(S_{\ell,z_\ell}\) is nonempty. Apply this to choices with \(z_\ell\mid K\), as justified above. An element \(b\) of the intersection is a unit modulo \(K\), and \(b^{m/\ell}\not\equiv 1\pmod K\) for every prime \(\ell\mid m\). Therefore its order is \(m\), and the least unit of order \(m\) is at most \(b\le1000\). This completes the exclusion.

| \(m\) | \(\lvert U_m\rvert\) | Numbers of choices for each \(\ell\), in increasing order | Total combinations covered |
|---:|---:|---|---:|
| 345600 | 143 | 5, 12, 17 | 1020 |
| 600600 | 140 | 18, 39, 21, 33, 32, 30 | 467026560 |
| 909216 | 152 | 10, 18, 24, 20, 17 | 1468800 |

The checker represents each subset by a bit mask. Given a current intersection \(T\), the most any one choice for a remaining prime \(\ell\) can delete is \(\max_z |T\setminus S_{\ell,z}|\). If the sum of these maxima over the remaining primes is less than \(|T|\), all completions of that branch have a common element. Otherwise the checker considers every choice for the next prime. This proves the intersection assertion for all combinations. Run `python3 check_million.py` to verify both the matching and the modular calculations.
