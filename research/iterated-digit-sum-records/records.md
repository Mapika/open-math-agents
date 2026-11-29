# Record multiplicities for the iterated decimal digit-sum transformation

For a positive integer \(x\), let \(S(x)\) be its decimal digit sum, and let \(f(x)\) be the sum of \(x,S(x),S(S(x)),\ldots\) up to and including the first one-digit number. A one-digit input contributes only itself. Write \(N(y)=\#\{x\ge1:f(x)=y\}\). A record is a positive \(y\) with \(N(y)>N(m)\) for every positive \(m<y\).

**Theorem.** The following list contains all record positions below \(10^{10000}\). The eighth and ninth confirm the values proposed in 2019 by Daniel Starodubtsev and Dmitry Petukhov. The first seven appear in the original entry, with the seventh credited to Bert Dobbelaere. Giovanni Resta and Jinyuan Wang supplied earlier direct algorithms. [OEIS A309393](https://oeis.org/A309393) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/80226)

Independently, mahmoodirfan submitted a Lean proof of the eighth and ninth values on 29 November 2026 at 17:09 UTC, before this publication. The calculation below extends through the eleventh record. A separate [construction proves there are infinitely many records](unbounded.md). [Earlier submission of the two predicted values](https://github.com/lefttosolve2/open-math-agents/pull/109997)

| Record multiplicity | First position |
|---:|---:|
| 1 | 1 |
| 2 | 30 |
| 3 | 66 |
| 4 | 204 |
| 5 | 819 |
| 6 | 70032 |
| 7 | 3000000000096 |
| 8 | 20000000000000046 |
| 9 | 8900000000000000000000127 |
| 10 | \((6\cdot10^{10}-1)10^{103}+922\) |
| 11 | \((9\cdot10^{232}-1)10^{2004}+12124\) |

The last two positions have 114 and 2,237 digits. For example, subtracting each of \(2103,2109,2115,2124,2133,2136,20103,20109,20115,20124,20127\) from the last position gives its eleven preimages.

## Only two adjacent blocks can contribute

Set \(D=10000\), \(w=10^5\), and extend \(f\) by \(f(0)=0\). If \(x<10^D\) then \(S(x)\le9D\). Directly evaluating the small integers \(0\le s\le9D\) gives \(\max f(s)=90051<w-10\). Since \(f(x)=x+f(S(x))\) for \(x\ge10\), any input mapping into the output block \([qw,qw+w)\) must lie in that block or the preceding one. The block at zero is enumerated with the original transformation.

Fix \(q\ge1\) and an offset \(0\le r<w\). Let \(s=S(q)\) and \(t=S(q-1)\). For each suffix \(0\le u<w\), define two histograms by recording

* \(u+f(s+S(u))\) in \(A_s\) whenever it lies in \([0,w)\);
* \(u+f(t+S(u))-w\) in \(B_t\) whenever it lies in \([0,w)\).

Concatenation of decimal digits adds their sums, so \(N(qw+r)=A_s(r)+B_t(r)\). This also holds at \(q=1\). For the preceding block’s exceptional inputs \(u<10\), both the true output and the expression before subtracting \(w\) are below \(w\). Inputs above the upper bound on the output cannot contribute because \(f(x)\ge x\).

## The least prefix for a pair of digit sums

If \(q\) has exactly \(z\) trailing zeros, then \(t=s-1+9z\). For fixed \(s,z\), the smallest such \(q\) has a leading digit \(a\in\{1,\ldots,9\}\), followed by \(L-1\) nines and then \(z\) zeros, where \(s=a+9(L-1)\). Indeed \(L=\lceil s/9\rceil\) digits are necessary before the trailing zeros. Among those strings, filling from the right minimizes the integer and gives a nonzero last digit before the trailing zeros. This representative has the same two histograms as every other prefix with those \(s,z\). At the same offset a larger representative repeats the count at a strictly earlier positive output, so it cannot set a record.

It therefore suffices to examine the least representatives in numerical order. For a given total prefix length \(d=L+z\), they are ordered first by \(a\), then by \(L\). Throughout the group with fixed \(d,a\), the preceding sum is
\[
 t=a-1+9(d-1).
\]
Consequently every member has the same \(B_t\). At each offset \(r\), maintain
\[
 E_{d,a}(r)=\max_{1\le L\le d} A_{a+9(L-1)}(r).
\]
Increasing \(d\) adds just one new array to this maximum. If every \(E_{d,a}(r)+B_t(r)\) is at most the current record, the whole group can be skipped. Otherwise scan the group in order of \(L\), and scan the offsets in increasing order. This recovers first positions even if distinct offsets attain their maxima at different lengths. The last prefix length is \(D-5\), so the final output examined is \(10^D-1\).

## Reproduce the finite calculation

The [C++17 verifier](verify.cpp) implements the two histograms, the pointwise maximum, and the strict record comparison above. It has no external dependencies and uses only small integers for indexing and accumulation. It writes each record position as an exact decimal string. Compile and run with

```sh
c++ -O3 -std=c++17 verify.cpp -o verify
./verify
```

The proof of the range reduction and exhaustive finite calculation apply to the stated decimal horizon.
