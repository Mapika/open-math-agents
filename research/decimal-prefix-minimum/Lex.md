# The globally lexicographically first infinite decimal-prefix sequence

Angelini and Falcoz define their sequence by lexicographic minimization over *infinite* sequences. The true minimum first term is 60, as shown in the [starting-value proof](Paper.md). The choice of a subsequent term can also require looking beyond the next locally valid move. [Original entry A316918](https://oeis.org/A316918)

The true first 26 terms are

```
60, 6, 7, 8, 9, 10, 1, 11, 12, 13, 15, 16, 18,
20, 2, 23, 25, 28, 31, 3, 35, 39, 43, 48, 53, 59.
```

Write $S$ for the current sum and $M$ for the largest used term. After these terms $S=595$, $M=60$. Once $M\ge9$ and $S\ge9(M+1)$, the ordinary locally greedy rule is always valid and gives the globally earliest continuation. Indeed $q=\lfloor S/9\rfloor>M$ is an unused candidate, and all valid moves $y$ satisfy $9y\le S$. For $y\le M$ the inequalities persist because the sum grows. For $y>M$ we have $y\ge10$ and $S+y\ge10y\ge9(y+1)$. Thus every one-step choice in this region admits an infinite continuation. From here the successive least unused valid terms start

```
66, 73, 81, 90, 100, 111, 123, 137, 152, 169, 17, 190, 19, 213,
21, 239, 24, 268, 27, 301, 30, 338, 34, 379, 38, 426, 4.
```

To check the finite prefix, put $b=10^k-1$. The interval $by\le S\le by+b$ permits only $y=\lfloor S/b\rfloor$, together with $y=\lfloor S/b\rfloor-1$ when $b\mid S$. Discard zero and used terms. For this prefix and the alternatives below all sums are less than 999, so only $b=9,99$ can occur. The list of sums before terms two through twenty-three is

```
60, 66, 73, 81, 90, 100, 101, 112, 124, 137, 152, 168, 186,
206, 208, 231, 256, 284, 315, 318, 353, 392.
```

The chosen move is the least candidate at every one of these sums. The only sums in this list allowing a second choice are 100, 206 and 315, with candidate sets $\{1,11\}$, $\{2,22\}$ and $\{3,34,35\}$ respectively.

At each of the remaining three choices there is exactly one smaller candidate. The table gives the entire branch from each such smaller choice. After that choice, each listed next move is forced, and the last state has no extension. This can be checked with the same two divisors, using the preceding prefix to determine which terms were used.

| Sum before choice | Candidate set | Selected | Complete smaller branch | Terminal sum |
|---:|---|---:|---|---:|
| 435 | 4, 48 | 48 | 4, 48, 54, 5 | 546 |
| 483 | 4, 53 | 53 | 4, 54, 5 | 546 |
| 536 | 5, 59 | 59 | 5 | 541 |

All smaller starts and every earlier alternative have now been exhausted. Together with the invariant, this determines the infinite lexicographically first sequence at every index.
