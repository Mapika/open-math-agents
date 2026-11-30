# A uniform error allowance for the remaining Boyd floor windows

Let $M=6\,852\,224$, $E=\{2,4,22,1130\}$ and $B(z)=5+z-z^{-1}-\sum_{e\in E}z^e$. Let $q$ and $\gamma$ be the short and full dominant reciprocal poles in the [packet expansion](https://github.com/Mapika/open-math-agents/blob/dc99e826fc235eb5f7d6f0f04c9169b9c00992b1/a6/saddle.md). They satisfy $5<\gamma<q<5.17$, $q-\gamma<2\,5^{-M}$. Put $U_g(z)=(1-gz)^2(1+z)$ and let $P_{i,g}(s)$ denote the Laurent coefficient of $U_g(z)/B(z)^i$ on the circle $|z|=.9$. Write $b(u)=5-|e^u-e^{-u}|-\sum_{e\in E}e^{eu}$.

For an input $n$ in the remaining gap $68\,522\,238\le n<4\,800\,000\,000$, put $k=1+\lfloor (n+4)/M\rfloor$ and $s=n+4-(k-1)M$. Thus $11\le k\le701$ and $0\le s<M$. For any real tilt $u\le0.00061$ with $b(u)>0$, define $W=e^{us}b(u)^k$. The centered difference $d_n=2\gamma c_{n+1}-\gamma^2 c_n-c_{n+2}$ of the full candidate satisfies
$$\left| W\{d_n-P_{k,\gamma}(s)-P_{k+1,q}(s-M)\}\right|<10^{-100}.$$
The same bound holds on replacing $P_{k,\gamma}$ by $P_{k,q}$. In particular, if the normalized main coefficient exceeds $10^{-21}$ and the adjacent short-pole coefficient at the negative index is nonnegative, the full candidate passes this floor window. This comparison lemma by itself does not establish those two hypotheses.

Indeed $\Re B(z)\ge b(v)$ on $|z|=e^v$. Use $v=1/2000$. Here $1/5<b(v)<1$ and the entire contour lies inside the previously verified short-pole-free outer radius $r_0=1.000605424862$. There are no poles crossed from $.9$ to $e^v$. The normalized contribution from $i=k-1$ is in absolute value at most
$$100\,b(u)^k b(v)^{-(k-1)}\exp((u-v)s-vM)
\le100\cdot5^{1401}\exp(-0.00039 M).$$
The absolute majorants decrease by $b(v)e^{-vM}<1/2$ at each step down in $i$. We used $|U_\gamma|<100$ on the chosen circle. Hence twice this bound covers all earlier packets.

The normalized short-denominator term is at most $10^7 r_0^{-n}W$ by the published estimate, and $W\le\exp(.00061 M)5^{701}$. On radius $.9$, $\Re B>1$ and $|U_\gamma|<100$. For $i\ge k+2$ the index is $s-(i-k)M\le-M$, so their total is at most $200\,(.9)^M W$. Finally $|U_\gamma-U_q|<100\cdot5^{-M}$ on this circle. Both root replacements together cost at most $200\,(.9)^{-M}5^{-M}W$. These statements follow from the absolutely convergent expansion into the short term and packets with $i\ge2$.

For explicit margins, $\log5<1.61$, $\log r_0>.00060$, $-0.11<\log(.9)<-0.10$, and $\log W<5400$. The sum of the four error bounds above is below $10^{-100}$. With a positive centered difference the exact determinant has the additional nonnegative square term. The strict upper floor bound and positivity of $c_n$ are supplied by the [all-index majorant](https://github.com/Mapika/open-math-agents/blob/9a576d0102d683134348edd614f04aa4a66fb7b4/research/boyd-eventual-order/majorant.md). This proves the claimed implication. [Previously verified prefix and tail](https://github.com/Mapika/unsolved/tree/2d12326334ea038829c8cbed01cc6598a97386d2)
