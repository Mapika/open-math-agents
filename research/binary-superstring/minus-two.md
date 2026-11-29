# Removing the all-ones word

For the binary shortest-superstring sequence A175808, Liangzhou Chen's 2026 endpoint conjecture also holds at $2^k-2$ for every $k\ge2$:
$$
a(2^k-2)=2^k-2.
$$
[Original statement](https://oeis.org/A175808)

For the lower bound use the [disjoint intervals of the endpoint proof](endpoints.md), choosing the length-$k$ words beginning with 1 except $1^k$. The omitted word would have reserved just its first bit, since $k\ge2$. The remaining words reserve $2^k-2$ positions.

For the upper bound use a binary de Bruijn cycle of order $k$ containing $0^k1^k$. Its existence follows from Fredricksen and Maiorana's theorem: the concatenation in lexicographic order of the binary Lyndon words of lengths dividing $k$ is a de Bruijn cycle. The concatenation begins with the words $0,0^{k-1}1$ and ends with $01^{k-1},1$. Indeed a nonconstant binary Lyndon word starts in 0, has length at most $k$, and ends in 1. The two stated length-$k$ words are Lyndon and lexicographically least and greatest respectively among the nonconstant candidates. Thus across the break the cycle contains $1^k0^k$, and its reversal gives the desired $0^k1^k$. [Moreno, *De Bruijn sequences and graphs in restricted languages*, Chapter 1](https://www.dim.uchile.cl/~emoreno/publicaciones/FINALES/tesis04_De_Bruijn_sequences_and_graphs_in_restricted_languages.pdf)

Start immediately after the first 1 of that $1^k$ run and take $2^k-2$ bits of the cyclic word. Its length-$k$ windows use exactly $2^k-k-1$ successive starting positions. The omitted $k+1$ cyclic starts are precisely those at the preceding $k$ zeros and at the first 1. Consequently this word contains every length-$k$ pattern that begins with 1 except $1^k$. Every shorter positive binary representation extends to such a pattern by appending zeros. This proves the upper bound.
