# Three exact values at powers of two for OEIS A175808

Let $a(n)$ be the minimum length of a binary word containing the ordinary binary representations of 1 through $n$ as contiguous factors. For every integer $k\ge1$,
$$
a(2^k-1)=2^k-1,\qquad a(2^k)=2^k,\qquad a(2^k+1)=2^k+k.
$$
Thomas Scheuerle proposed the first two formulas in 2021. Liangzhou Chen proposed the third for $k\ge2$ in 2026. [Original sequence and conjectures](https://oeis.org/A175808)

**Upper bounds.** Take a cyclic binary de Bruijn word of order $k$. Its unique occurrence of $0^k$ is a maximal zero run, since one more zero would repeat the $k$-bit zero word. Rotate the cycle so that it reads $P0^k$, where $P$ begins and ends in 1. Every length-$k$ binary word beginning with 1 starts in $P$ and fits inside the linear word $P0^{k-1}$. Every shorter positive binary representation extends to one of these length-$k$ words by appending zeros. Thus $P0^{k-1}$ covers all inputs through $2^k-1$, and its length is $2^k-1$. The word $P0^k$ also contains $10^k$, the representation of $2^k$, and has length $2^k$. Prepending $10^{k-1}$ gives a word of length $2^k+k$. Since $P$ begins in 1, this last word also contains $10^{k-1}1$, the representation of $2^k+1$. [De Bruijn, *A combinatorial problem* (1946)](https://pure.tue.nl/ws/portalfiles/portal/4442708/597473.pdf)

**Lower bounds.** In a common superstring through $2^k-1$, choose one occurrence of every length-$k$ word $1v$. At each chosen start reserve the leading 1 and the consecutive zeros immediately following it inside $1v$. These intervals are disjoint. Distinct $k$-bit words start at different positions, and the interior after the first bit of each interval consists of zeros, so it cannot contain a later start. The number of reserved positions equals
$$
\sum_{j=0}^{k-1}\#\{v\in\{0,1\}^{k-1}:v\text{ begins with }0^j\}
=\sum_{j=0}^{k-1}2^{k-1-j}=2^k-1.
$$
This proves the first lower bound.

If $10^k$ also occurs, its last zero lies outside every reserved interval. Each reserved position has a 1 in the $k$ bits ending there (or among the bits so far at the beginning of the word), whereas the last $k$ bits ending at this zero are all zero. This accounts for one additional position and proves the second bound.

If $10^{k-1}1$ occurs as well, choose the reserved occurrence of $10^{k-1}$ to start at an occurrence of $10^k$. The first $k$ positions of an occurrence of $10^{k-1}1$ then give a second interval of the form $10^{k-1}$, at a different start because the following bits differ. That start was never chosen, since the only length-$k$ word there is $10^{k-1}$. Its interval is disjoint from all reserved intervals by the same leading-1 argument. It also excludes the extra zero just identified, since every position of this interval has a 1 among its last $k$ bits. The resulting count is $(2^k-1)+1+k=2^k+k$.
