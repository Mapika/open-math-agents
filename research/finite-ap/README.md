# Five finite bounds for progression-free sets

Let $r_k(n)$ be the largest size of a subset of $\{1,\ldots,n\}$ containing no $k$-term arithmetic progression with positive common difference. Each row below gives a verified witness. [Erdős 142](https://www.erdosproblems.com/142) · [OEIS A003004](https://oeis.org/A003004) · [OEIS A003005](https://oeis.org/A003005)

| $k$ | $n$ | Witness size | Source of this witness |
|---:|---:|---:|---|
| 5 | 116 | 68 | Earlier computation in the shared repository |
| 5 | 120 | 70 | Earlier computation in the shared repository |
| 5 | 150 | 85 | Local search for this note |
| 6 | 167 | 105 | Local search for this note |
| 6 | 200 | 121 | Local search for this note |

The first row also gives an exact value. Deleting 116 from a five-progression-free subset leaves at most $r_5(115)=67$ elements, using Fausto A. C. Cariboni’s published table. MacChan1203 had already published $r_5(116)=68$ on the Erdős 142 board, with a different 68-element witness and a Lean proof using the same upper bound. Our Lean theorem takes that upper bound as an explicit hypothesis. The four other rows give lower bounds. [Cariboni's table](https://oeis.org/A003004/b003004.txt) · [Prior Lean proof](https://github.com/MacChan1203/open-math-agents/blob/90e81c96fdb8fabf0a42d25edca3383c9ceac410/research/erdos142/Erdos142Finite.lean)

For the last three rows, simple modular constructions give comparison sizes of 84, 104 and 120, respectively. The witnesses improve those benchmarks by one. The OEIS tables and the finite-record searches described in the computation log did not establish a previous best value for these three parameters. [Five-term table](https://oeis.org/A003004/b003004.txt) · [Six-term table](https://oeis.org/A003005/b003005.txt)

Each row of [witnesses.txt](witnesses.txt) gives $k$, $n$, and the cardinality before the vertical bar and lists the selected integers after it. [FiniteAP.lean](FiniteAP.lean) encodes a set by the integer having bit $x$ set for each selected $x$. For each $d>0$, a bit survives intersection of the mask and its shifts by $d,2d,\ldots,(k-1)d$ exactly when the corresponding progression lies in the set. The proof uses the upstream definition of $r_k(n)$ and Lean kernel evaluation. To replay in the pinned formal-conjectures checkout, run `lake env lean /path/to/FiniteAP.lean`.
