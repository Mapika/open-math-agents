# Independent integer counts

Start with the four-cell enumeration and notation $B(d,i)=[z^d]F(z)^i$ in the [factorial proof](factorial.md), where $F=z(1-z)/(1+z)$. Remove the factorial cutoff. For each fixed coefficient degree, the two formally infinite cell sums are finite since $F$ has valuation one. For each $i\ge l$, put
$$
G_{i,l}(z)=\sum_{j\ge0}\binom{i+j}{i}(l+j)!F(z)^j.
$$
Write $T=(F/F')\partial_z=z(1-z^2)\partial_z/(1-2z-z^2)$. Since $TF^j=jF^j$, the binomial and factorial ratios give
$$
G_{i+1,0}=G_{i,0}+TG_{i,0}/(i+1),\qquad
G_{i,l+1}=(l+1+T)G_{i,l}.
$$
Every division in the first identity is exact in the integer coefficient ring because $j\binom{i+j}{i}/(i+1)=\binom{i+j}{i+1}$. The initial series is $G_{0,0}=\sum_{j\ge0} j!F^j$. The contribution to $a(2h+e)$ is summed over $b+d=h$. Use $(i!/l!)([z^b]G_{i,l})^2$ times $B(d+e,i)B(d,l)$, including the reflected factor $B(d+e,l)B(d,i)$ when $i>l$. This follows from the factorization of the four-cell multiplicity in the factorial proof. Terms have $d\ge\max(0,i-1)$, which justifies shortening the far-side series in each row. The total is independent of the conjectured operator. [Exact enumerator](exact.py)

The independently computed table through $n=2100$ has SHA-256 `af095c02022055ed8024dfb65391e2f1a59dc480e12f2bc754ee6cd945420b5f`. It reproduces all 601 entries from Matsuo's published table and gives exact zero for all 2076 registered recurrence windows, of which 1500 extend past Matsuo's table. The other known lists generated from a guessed recurrence were not used. [Original OEIS source](https://oeis.org/A110128) · [Verification](verify_exact.py)

## Extending the modulus to 350 factorial

Take $K=350$ in the [all-index factorial criterion](factorial.md). On each parity the counts for half-indices $h\ge350$ agree modulo $350!$ with an integer-valued polynomial of degree at most 699. Use 700 true values per parity from indices 700 through 2099 to propagate this congruence, separately on each parity, by integral differences. The independently calculated count at index 2100 supplies a held-out check. This extension supplies every count modulo $350!$ up to index 2251. It therefore supplies the $6K+2\cdot64-1=2227$ starting windows needed by the factorial criterion. All give zero modulo $350!$. The calculation does not propagate using the conjectured recurrence. [Difference checker](review_factorial_table.py)

The reviewer tested the sign, truncation and exact contiguous ratios, checked the literal counts at $n\le9$, compared Matsuo's data, and implemented a separate Hankel matrix contraction modulo 101. [Independent count checker](review_exact.py)
