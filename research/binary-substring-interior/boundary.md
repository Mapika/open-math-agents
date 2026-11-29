# Power-of-two crossings require a prefix

For the greedy binary substring sequence [A316994](https://oeis.org/A316994), write $S$ and $S+x$ for successive positive partial sums. Each power of two above the seed is crossed exactly once. At such a crossing, every occurrence of the binary word for $x$ in the word for $S+x$ begins at its most significant bit. In particular the sequence has infinitely many prefix steps.

Indeed $x\le S$ at every step, by the admissible fresh prefix candidate $S$ after the second term, with the initial step $2\longmapsto3$ checked separately. Suppose $S<2^j\le S+x$. Then $S+x<2^{j+1}$, so its binary length is $j+1$. A nonprefix occurrence of $x$ with $k$ suffix bits below it would give
$$
 S+x=P2^m+R,\qquad m=\mathrm{length}(x)+k\le j,
 \qquad x\le 2^k x\le R <2^m .
$$
Here $P$ is the nonempty leading block and $R$ contains the occurrence and its suffix. Subtracting $x$ leaves both sums in $[P2^m,(P+1)2^m)$. Since $2^j$ is a multiple of $2^m$, it cannot lie strictly above the first sum and at or below the second. The required prefix occurrence follows. The sums tend to infinity and $x\le S$ prevents any one step crossing two powers of two.

This condition allows strictly internal large jumps elsewhere. The permutation conclusion still requires controlling such jumps.
