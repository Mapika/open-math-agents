# Karttunen’s two squarefree walks coincide

Antti Karttunen’s 2018 [A303769](https://oeis.org/A303769) asks whether the rightmost-bit walk suggested by David A. Corneth encodes the largest-unseen-divisor walk [A303762](https://oeis.org/A303762). We prove the conjecture for every index. We also give the exact first appearances of the successive primes [A302774](https://oeis.org/A302774), and hence prove the pattern for the round lengths observed in [A303749](https://oeis.org/A303749).

Write a binary mask as a finite subset of the nonnegative integers, and encode it multiplicatively by the product of the corresponding primes, with bit 0 representing 2. The empty mask encodes 1. For a given mask the divisor walk can remove any nonempty subset, whereas the bit walk can remove only one bit. Thus the difference between the definitions requires proof even though the two orders agree on one-bit deletions.

## A ternary index for the turns

Write $k$ in ternary with leading zeros. Read its digits as base-four digits. Make one possible change. Find the lowest nonzero digit. If this is a 2, go upward past its complete run of consecutive 2s. If the first different digit is 1, change the original lowest 2 to a 3. The resulting mask is $U_k$, with $U_0=0$. For example $k=15=(120)_3$ gives $U_{15}=(130)_4=28$.

Block 0 consists of 0. For $k>0$, let $P_k=U_{k-1}\cup U_k$. Block $k$ lists the masks starting at $P_k$ and ending at $U_k$, deleting bits of $P_k\setminus U_k$ in increasing order. Each block is nonempty, with no repetitions, and is numerically decreasing. We concatenate the blocks in order. The step from the end of block $k$ to the start of block $k+1$ adds one bit. This last fact and the following four properties are certified below for unbounded integers.

1. Different blocks are disjoint.
2. At $U_k$, every submask has appeared. Among absent bits below the unique bit added to reach $P_{k+1}$, setting any one gives a mask that has appeared.
3. At a downward move from $X$ clearing bit $i$, clearing any set bit of $X$ below $i$ gives a mask that has appeared.
4. At such a downward move, $X$ has at most one set bit below $i$.

Here “has appeared” includes the present entry. Properties 1–3 imply the rightmost-bit rule. The next mask is fresh, since each block is repetition-free and the blocks are disjoint. For the divisor rule, if removing a subset instead of bit $i$ were to give a *larger* proper divisor, the product of the primes removed would have to be strictly smaller than prime $i+1$ (with primes numbered from 1). Every removed bit must then be below $i$. By property 4 the deletion is a singleton and property 3 rules it out. At an upward move, property 2 rules out every proper divisor, and taking the smallest allowable prime agrees with setting the least allowable bit. These arguments start from 1 and 0, so induction identifies both source sequences with the same infinite concatenation. Squarefree factorization gives exactly the map A048675 in the question.

## Finite-state proof of the structural properties

The accompanying files `definitions.mona` and `checks.txt` are the complete input to a decision procedure in the weak monadic second-order theory of one successor (WS1S). Each set variable ranges over **all finite sets of nonnegative integers**. Each position variable ranges over **all nonnegative integers**. One can reproduce the checks with [MONA](https://www.brics.dk/mona/) 1.4-18 by running `python3 check.py` with `mona` on the executable path. The driver checks each closed sentence independently and rejects any result other than validity. This uses the automata decision procedure of Henriksen et al. and Klarlund–Møller–Schwartzbach, which recursively compiles formulas to finite automata and decides universal validity by language emptiness. It has no word-length parameter.

Here is a translation guide for independently checking the predicates.

* A counter $K$ stores ternary digits in bit pairs $2i,2i+1$, in order of increasing significance, with pair 11 disallowed. Because the encoding preserves order, `lt` compares the highest differing bit. `inc(K,J)` changes a digit 0 to 1 or 1 to 2, resets the lower digits from 2 to 0 and keeps all higher bits. The first three checks also verify existence, predecessor existence away from zero, and uniqueness of the successor.
* `flag(K,i)` adds the low bit of the lowest nonzero digit under exactly the run condition above. Thus `up(K,U)` is the graph of the everywhere-defined $U_k$. `tip(K,P)` computes $P_k$, including $P_0=0$.
* `block(K,X)` says that for some position $i$, $X$ consists of $U_k$ together with the bits of $P_k$ at positions at least $i$. Choosing $i=0$ gives the peak; a cutoff above the largest bit gives the endpoint. Repeated cutoff descriptions name the same single mask in the strictly decreasing list.
* `seen(K,X,Y)` looks for $Y$ in an earlier block, or in the current block with $Y\ge X$. The order here is numeric, since the current block runs downwards. `liftbit` and `rembit` identify, respectively, the sole new bit between endpoints and the least remaining surplus bit.
* After the three counter checks, the remaining six closed sentences verify the unique added bit, block disjointness, closure of the upward history under submasks of its current endpoint, earlier availability tests for all smaller possible additions and deletions, and the one-lower-bit bound. Because $U_k$ exists for every $k$, every block occurs; because every block is nonempty, the infinite concatenation defines a mask at every ordinary sequence index.

## Exact round lengths

If bit $h$ is introduced for the first time on leaving $U_{k-1}$, its zero-based position in the walk is
$$T_h=2(k-1)-|U_{k-1}|+1.$$
Indeed there has been exactly one upward step per completed nonzero block. The difference between the counts of upward and downward steps is the current population. The top bit of $U_k$ is precisely the top bit of the unmodified base-four encoding, since replacing 2 by 3 in the lowest nonzero digit preserves its top bit. Hence the endpoint lengths are nondecreasing. In each positive block the peak contains its terminal mask, and its other bits lie in the previous endpoint. So the first appearance of a new top bit is at the peak of that block, and the top bit never falls thereafter.

For $h=2m$ the first counter is $k=3^m$, and $k-1$ has $m$ twos, with no correction. For $h=2m+1$ the first is $k=2\cdot3^m$; $k-1$ has a leading 1 followed by $m$ twos, so its population is $m+2$ when $m\ge1$ and 1 when $m=0$. Thus
$$T_{2m}=2\cdot3^m-m-1\quad(m\ge0),\qquad T_1=2,\qquad T_{2m+1}=4\cdot3^m-m-3\quad(m\ge1).$$
These are A302774 at argument $h+1$. The difference $T_{h+1}-T_h$ gives A303749 at the same argument. It starts with $1,2$; for $m\ge1$, the counts at $h=2m,2m+1$ are $2\cdot3^m-2,\ 2\cdot3^m+1$, respectively.

The same peak settles a further observation in [A302775](https://oeis.org/A302775). Number the primes $p_1=2,p_2=3,\ldots$. The first term with $p_{2m+1}$ occurs when $k=3^m$. Its peak contains bit $2m$ and precisely the old bits $1,3,\ldots,2m-1$. Thus the term is $p_{2m+1}\prod_{j=1}^m p_{2j}$. Dividing the $(2m+1)$st primorial by it gives $\prod_{j=1}^m p_{2j-1}$, as conjectured for $m\ge1$ in terms of [A066205](https://oeis.org/A066205).
