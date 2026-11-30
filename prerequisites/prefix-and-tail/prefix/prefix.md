# A connected prefix for Boyd's floor orbit and an eventual-order threshold

Let $M=6\,852\,224$, let $a_0=6$, $a_1=31$ and $a_{n+2}=\lfloor a_{n+1}^2/a_n\rfloor$. The coefficients $c_j$ of Boyd's proposed series agree with $a_j$ for every $0\le j\le 10M-1=68\,522\,239$. If the orbit satisfies any eventual rational homogeneous linear recurrence of order at most $40\,600\,000$, then Boyd's generating function is exact and the least possible order is $M$. The existence of such a recurrence remains open. [Boyd's proposal](https://oeis.org/A275904) · [Earlier prefix and order dichotomy](https://github.com/Mapika/open-math-agents/blob/9a576d0102d683134348edd614f04aa4a66fb7b4/research/boyd-eventual-order/gap.md) · [Global upper floor inequality](https://github.com/Mapika/open-math-agents/blob/9a576d0102d683134348edd614f04aa4a66fb7b4/research/boyd-eventual-order/majorant.md) · [Packet expansion](https://github.com/Mapika/open-math-agents/blob/dc99e826fc235eb5f7d6f0f04c9169b9c00992b1/a6/saddle.md)

## Centered difference and the two relevant packets

Use the notation of the references. Put $E=\{2,4,22,1130\}$, $A=6+z-\sum_{e\in E}z^e$, $D=1+z-zA=-zB=(1-qz)R$. Boyd's full numerator and denominator are $A-z^M$ and $D+z^{M+1}$, with leading reciprocal pole $\gamma$. The published bounds are $5<\gamma<q<5.17$, $q-\gamma<2\cdot5^{-M}$, $r=1.000605424862$, $|1/R|\le K=80000$ on the disk of radius $r$, and $|D|>10^{-4}$ on its boundary.

The centered difference $d_n=2\gamma c_{n+1}-\gamma^2c_n-c_{n+2}$ is a short term of magnitude $<10^7r^{-n}$ plus packets $[z^{s_i}](1-\gamma z)^2(1+z)B^{-i}$ for $i\ge2$, where $s_i=n+4-(i-1)M$. Brackets denote Laurent coefficients on $|z|=.9$. For $3\le k\le10$ write $j=n+2-(k-1)M$, $0\le j<M$, so $s_i=j+2+(k-i)M$.

After multiplying by $r^j$, the short term and indices $i<k$ have combined modulus below $2^{-200}$ by the radius-$r$ estimate $|1/B|<11000$, $|(1-\gamma z)^2(1+z)|<150$ and the factor $r^{-M}$. The short term gains at least $r^{2-2M}$. At indices $k,k+1$, replacing $\gamma$ by $q$ costs below $2^{-200}$ altogether, using $r^M<2^{7000}$, $|(1-\gamma z)^2-(1-qz)^2|\cdot|1+z|<100\cdot5^{-M}$ and the same circle. On $|z|=.9$, $\Re B\ge 5-|.9-1/.9|-\sum .9^e>1$. The sum $i\ge k+2$ thus contributes at most $3000(.9r)^M<2^{-200}$ after scaling, since $s_{k+2}\le1-M$ and each subsequent term gains another factor $.9^M$. All rational comparisons are in bounds.py.

Put $\beta=1/(qr)<1/5$, $T_k(z)=(1+rz)/R(rz)^k$, and let $Y_{k,h}(j)$ be the coefficient at index $j$ of $T_k(z)/(1-\beta/z)^h$ on the unit circle. Use $h=0$ as the causal input. After the scalar replacement the main packet is exactly
$$r^{-j}q^{-(k-2)}Y_{k,k-2}(j),$$
since $B=(qz-1)R/z$. For $k+1$ it is $r^{-(j-M)}q^{-(k-1)}Y_{k+1,k-1}(j-M)$. The gain from proving positivity at negative offsets is that even the windows straddling a change of packet are covered.

For every $h\ge1$ we have $Y_{k,h}(t)=Y_{k,h-1}(t)+\beta Y_{k,h}(t+1)$. The causal initial coefficients at $t<0$ vanish. Thus if $Y_{k,h}(0)>0$ for all $1\le h\le k-2$, induction first over $-t$ and then over $h$ gives positivity of all those filters at every $t<0$. These boundary tests are included for $3\le k\le11$. In addition the finite sweep gives $Y_{k,k-2}(j)>2^{-91}$ for $3\le k\le10$ and $0\le j<M$. Since $6^{-8}2^{-91}>3\cdot2^{-200}$, it follows that $d_n>0$ on $2M-2\le n\le10M-3$. The known global upper floor inequality and the identity
$$c_{n+1}^2/c_n-c_{n+2}=d_n+(c_{n+1}-\gamma c_n)^2/c_n$$
give the floor rule at every such index. The earlier prefix overlaps this interval. Induction gives agreement through term $10M-1$.

## Reproducing the integer sweep

Run inputs.py, compile prefix.c with GMP linked and assertions enabled, then run `./prefix 3 10`, `./prefix 11 11 1` and `python3 bounds.py`. constants.py is the earlier dyadic root certificate. All fixed-point values use denominator $S=2^{448}$.

The program produces $T_k$ using $k$ causal filters $1/R(rz)$, starting with input $1+rz$. For $R_j=[z^j]R$ the weight at lag $j\ge1$ is $-r^jR_j=r^j\sum_{l>j}D_lq^{j-l}$, by backwards division of $D$ by $1-qz$. The terms with $l\le23$ give 22 weights, rounded to error less than $1/S$. The final term $l=1131$ contributes $(r^{1130}/q)\beta^t$ at lag $1130-t$, $0\le t\le1129$. The program accumulates this geometric sum backwards for chunks of 256 indices from previously computed causal states, with at least 384 terms at every requested index. The largest $t$ used is 639, so every retained weight is a legal positive lag. The residual from omitted weights is at most $2T(1/5)^{384}$, where $T=2^{110}$ bounds the magnitudes of all stored causal and backward outputs used. These state bounds are asserted during the run.

For each causal output the other contributions to the coefficient residual total at most $64T/S$. In detail, the short weights cost at most $(22T+1)/S$. The remote geometric accumulator has absolute value at most $5T/4$ under the computed multiplier $<1/5$. Accumulated multiplier and truncation errors from the backward sweep are at most $(5/4)(5T/4+1)/S$. Multiplication by the remote prefactor (less than 1), rounding, and the rounded first input cost less than $(5T/4+3)/S$ in addition. The bounds on all input roundings follow from inputs.py. The per-step residual $\delta$ is therefore less than $2^{-331}$. Truncate each residual after the computed causal range. Causality preserves all coefficients up to that point. By Parseval the convolution operator $1/R(rz)$ has norm at most $K$ on $\ell^2$. There are fewer than $2700^2$ computed indices. Thus the error in every causal state through depth 11 is at most $2700\delta\sum_{k=1}^{11}K^k<2^{-130}$.

For the backward coefficient sweep, each output chunk includes an overlap of 384 further terms. Its artificial zero initialization amounts to truncating the causal input before applying $h\le9$ geometric filters. An exact causal coefficient at any future index has modulus at most $3K^{11}$ by Cauchy's estimate. At every retained output, the omitted absolute contribution is at most
$$3K^{11}2^9 (2/5)^{384}/(1-2/5)$$
because $\binom{t+h-1}{h-1}\le2^{t+h}$. Each backward filter has $\ell^\infty$ norm at most $5/4$. Errors from the rounded multiplier and division contribute at most $9(5/4)^9(3T/S)$, and the original causal error at most $(5/4)^9 2^{-130}$ (bounds.py uses the sharper causal bound). Together they give error below $2^{-120}$. The program checks every retained normalized output above $2^{-90}$ and all required zero-index intermediate outputs above $2^{-90}$.

## Consequence for eventual order

The earlier norm obstruction applies at $N=10M-2$ with both terms $a_N,a_{N+1}$ now certified. If the limiting ratio $L$ differs from $\gamma$ and the orbit obeys an eventual recurrence of order $d$, the earlier result gives
$$1\le12^{d-1}\frac{12(M+1)(5.17)^M}{6(5.15)^N}.$$
The independent integer inequalities in bounds.py contradict this for $d\le40\,600\,000$. The case $L=\gamma$ forces the full formula by the previously proved first-difference bound; its reduced denominator has degree $M$.
