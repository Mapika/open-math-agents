# Which integers can start a decimal-prefix sequence?

A positive integer $m$ is the first term of an infinite sequence of distinct positive integers in which each partial sum starts with its last term if and only if

$$
m\in\{60,61,62,63\}\quad\hbox{or}\quad m\ge66 .
$$

In particular, the feasible starting values have two gaps above the minimum. [Angelini–Falcoz’s original question](https://oeis.org/A316918)

Write $S$ for the current sum and $M$ for the largest used term. When $M\ge9$ and $S\ge9(M+1)$, the term $\lfloor S/9\rfloor$ is admissible and larger than $M$. Its inclusion preserves these inequalities: if $x=\lfloor S/9\rfloor$, then $S+x\ge10x\ge9(x+1)$. Iteration constructs an infinite sequence.

**All large starts.** Let $m\ge99$. From the initial sum $m$, attempt to append $q=\lfloor S/9\rfloor$ at every step. The decimal prefix condition holds because $S+q=10q+(S\bmod9)$. These proposed terms start with $\lfloor m/9\rfloor\ge11$ and increase strictly, since the next proposed term is $\lfloor(S+q)/9\rfloor\ge q+1$. The only possible obstruction is a collision with the initial term $m$. If this never occurs, iteration already gives the desired infinite sequence.

If $q=m$, then $9m\le S\le9m+8$. Instead append $y=\lfloor S/99\rfloor$, so $S+y=100y+(S\bmod99)$. The remainder may be padded to two decimal digits. We have $y\ge9$ and $y<\lfloor m/9\rfloor$, since $(9m+8)/99 < m/9-1$ for $m\ge99$. Thus $y$ is unused, and the largest term so far remains $m$. The new sum is at least $9m+9$, reaching the region of infinite continuation.

**Remaining starts.** The starting-value proof exhausts all branches from $1$ through $59$ within five terms. From $64$ the only next term is $7$, leaving sum $71$ with no extension. From $65$ the forced terms $7,8$ leave sum $80$, also with no extension. For the other 37 starts below 99, the following finite certificate gives an infinite continuation for each one.

Until $S\ge9(M+1)$, choose the least unused valid term, except that for starts $60,68,70$ choose the greatest unused valid term throughout this finite stage. Compute valid terms by looping over $b=9,99,999,\ldots$ with $b\le S$. Include $\lfloor S/b\rfloor$ and, when $b\mid S$, its predecessor, discarding zero and used terms. Indeed $S+x$ begins with $x$ exactly when $bx\le S\le bx+b$ for one of these $b$. Every one of the 37 runs reaches $S\ge9(M+1)$. The accompanying verifier checks each move against its ordinary decimal string as well. [Finite certificate](starts.py)
