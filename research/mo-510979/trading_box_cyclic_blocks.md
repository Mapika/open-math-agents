# A periodic-block obstruction for optimal odd box trades

Let $n=2m+1\equiv3\pmod4$, $n\ge7$. Consider a schedule of $m$ consecutive blocks of $n$ trades. Suppose all block histories arise from the first by iterating one box permutation $s$ and one token permutation $\sigma$, and that $\sigma$ is an $n$-cycle. Thus, writing $M_i$ for the token-to-box bijection at time $i$, the symmetry requires
$$M_{rn+i}=s^r M_i\sigma^{-r}\qquad(0\le r<m,\ 0\le i\le n).$$
**Theorem.** Such a schedule cannot cover every token–box incidence. This rules out cyclically rotating the token labels of a length-$n$ block through $m$ successive copies, regardless of the box permutation. [Source problem](https://mathoverflow.net/questions/510979)

The total length is $mn=\binom n2$. At that length coverage requires each token to move $2m$ times with a new box at every arrival. Index tokens by $x\in\mathbb Z/n$ so that $\sigma(x)=x+1$, and let $v_x$ count the moves of $x$ in the first block. Then $\sum_{r=0}^{m-1}v_{x-r}=2m$ for all $x$, giving $v_x=v_{x-m}$. Since $\gcd(m,n)=1$, each $v_x=2$.

Write $f(x)=M_0(x)$ and write $g(x)$ for the box of $x$ after its first move in the first block. At the block endpoint the box is $sf(x-1)$ by the symmetry. The complete history of token $x$, recording a shared endpoint of two successive blocks just once, is therefore the union of the two multisets
$$
\{s^r f(x-r):0\le r\le m\},\qquad
\{s^r g(x-r):0\le r<m\}.
$$
Together these contain each of the $n$ boxes exactly once. Subtracting the corresponding multiset for $x-1$ after applying $s$ gives the two-element multiset equality
$$
\{f(x),g(x)\}=\{s^{m+1}f(x+m),s^m g(x-m)\},
$$
using $x-m-1=x+m$ modulo $n$.

For integer $j$ let $z_j=s^{-mj}f(mj)$ and $p_j=s^{-mj}g(mj)$. Then
$$
\{z_j,p_j\}=\{s^n z_{j+1},p_{j-1}\}.
$$
Call $j$ a break if $z_j\ne s^n z_{j+1}$. At a break $p_j=s^n z_{j+1}$ and $p_{j-1}=z_j$. At every other index $p_j=p_{j-1}$ and $z_{j+1}=s^{-n}z_j$. The pattern of breaks is periodic with period $n$, since increasing $j$ by $n$ acts on all entries by $s^{-mn}$.

If $s$ has an even cycle $C$ of length $L$, it is a proper cycle because $n$ is odd. The list $f(mj)$ ranges over all boxes in each period, so some consecutive pair lies in different $s$-cycles, producing a break. Partition a period, starting immediately after a break, into the segments $j+1,\ldots,k$ between successive breaks $j,k$. Each segment stays in a single $s$-cycle. For a segment in $C$, the equalities at the two breaks and all intervening nonbreaks give $z_k=s^n z_{j+1}$ and $z_k=s^{-n(k-j-1)}z_{j+1}$. Hence its length $k-j$ is a multiple of $L/\gcd(L,n)$.

Within each such segment, successive original boxes $f(mj)$ are related by $s^{m-n}=s^{-(m+1)}$. As $m$ is odd, this is an even power: the whole segment is in one of the two alternating parity classes of $C$. Each parity class has $L/2$ elements and is partitioned into segments with sizes divisible by $L/\gcd(L,n)$. This would force $\gcd(L,n)$ to be even, impossible. Thus every cycle of $s$ is odd.

Finally, the transition $M_n= sM_0\sigma^{-1}$ has relative sign $\operatorname{sgn}(s)\operatorname{sgn}(\sigma)=+1$, since every cycle of $s$ is odd and $\sigma$ is an odd-length cycle. The first block contains $n$ transpositions, an odd number, and therefore has relative sign $-1$. This contradiction proves the theorem.

An [independent finite incidence-array search](trading_box_cyclic_blocks.py) fixes the initial configuration and exhausts the odd box permutations. At order seven none of the 2,520 permutations supports the necessary histories. At order five, ten of the 60 odd permutations satisfy these history constraints.
