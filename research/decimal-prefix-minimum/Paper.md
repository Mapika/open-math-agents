# The least starting value for decimal-prefix partial sums is 60

Eric Angelini and Jean-Marc Falcoz asked whether a sequence of distinct positive integers in which every partial sum begins with its last term can continue forever from a starting value below 61. Their example from 60 stops after taking 5. Its listed terms sum to 546, one more than the printed total. A different continuation from 60 is infinite. In fact, 60 is the smallest possible start. [Original entry A316918](https://oeis.org/A316918)

Use the following 26 terms.

```
60, 6, 7, 8, 9, 10, 1, 11, 12, 13, 15, 16, 18,
20, 2, 23, 25, 28, 31, 3, 35, 39, 43, 48, 53, 59.
```

Their partial sums are

```
60, 66, 73, 81, 90, 100, 101, 112, 124, 137, 152, 168, 186,
206, 208, 231, 256, 284, 315, 318, 353, 392, 435, 483, 536, 595.
```

At each subsequent step, given the current sum $S$, append $q=\lfloor S/9\rfloor$. Since $S=9q+r$ for $0\le r<9$, the new sum $10q+r$ appends one decimal digit to $q$. The first such term is 66, larger than every earlier term. Whenever $q\ge9$, the next term $\lfloor(10q+r)/9\rfloor$ is strictly larger than $q$. This gives the promised infinite continuation.

**Minimality.** Suppose that $S>0$ is the sum before adjoining a positive integer $x$. The prefix condition is equivalent to $S=(10^k-1)x+d$ for some $k\ge1$ and $0\le d\le10^k-1$. This includes equality at the upper endpoint when every appended digit is 9. In particular, if $S<99$, all possible terms satisfy

$$
1\le x\le\lfloor S/9\rfloor,\qquad S\le9x+9 .
$$

Here is a complete finite certificate for smaller starts. A state is a nonempty list of chosen terms. Start with the 59 singleton lists. Replace each list by all legal one-term extensions computed from the displayed inequalities, discarding already used terms. At each level the largest sum stays below 99, so the inequalities describe all continuations. The columns give the number of states and the largest sum at that level.

| Terms | States | Maximum sum |
|---:|---:|---:|
| 1 | 59 | 59 |
| 2 | 56 | 65 |
| 3 | 23 | 72 |
| 4 | 5 | 80 |
| 5 | 1 | 80 |
| 6 | 0 | — |

No sequence from a smaller start can reach six terms. The infinite continuation from 60 also shows why a locally greedy finite path does not decide the globally lexicographically earliest infinite continuation.
