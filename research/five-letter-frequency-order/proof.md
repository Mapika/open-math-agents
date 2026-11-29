# The five-letter frequency-order conjecture

Let $a(n)$ be the number of words of length $n$ over five labeled letters whose frequencies satisfy $c_1\ge c_2\ge c_3\ge c_4\ge c_5$. Alois P. Heinz introduced the sequence in 2013. Václav Kotěšovec conjectured in 2014 that $a(n)\sim 5^n/120$. [OEIS A226875](https://oeis.org/A226875)

**Theorem.** For every $n\ge0$,
$$
0\le \frac{a(n)}{5^n}-\frac1{120}
\le 10\sqrt{\frac5{4(n+1)}}.
$$
Consequently $a(n)\sim 5^n/120$ as $n\to\infty$.

Xinjun Wang proved Kotěšovec’s analogous four-letter conjecture with an error of order $4^n/\sqrt n$. We use Wang’s symmetry argument and bound the new five-letter tie count by a binomial sum. [Wang’s four-letter proof, Theorem 1](https://doi.org/10.5281/zenodo.20564977)

For each word $w$, let $s(w)$ be the number of orders of its five letters which sort their frequencies weakly decreasingly. Relabeling is a bijection, so $\sum_w s(w)=120a(n)$. Every word admits a sorting order. If all five frequencies differ, its sorting order is unique. Thus $0\le a(n)-5^n/120\le B(n)$, where $B(n)$ counts words with a tie between at least two frequencies. If $D_n$ counts words with the same frequency for two specified distinct letters, then $B(n)\le10D_n$.

Give the first specified letter weight $z^2$, the second weight 1 and the remaining three letters weight $z$. A word of length $n$ with counts $c_1,c_2$ in the two specified positions contributes $z^{n+c_1-c_2}$. Since $z^2+3z+1=(1+z)^2+z$, the binomial theorem gives
$$
D_n=[z^n](z^2+3z+1)^n
=\sum_{k=0}^n \binom nk\binom{2k}{k}.
$$

Write $C_k=\binom{2k}{k}$. Then $(k+1)C_k^2\le16^k$ for every $k\ge0$. The case $k=0$ is equality. The induction step uses $(k+1)C_{k+1}=2(2k+1)C_k$ and
$$
16(k+1)^3-4(k+2)(2k+1)^2=12k+8>0.
$$
Applying Cauchy–Schwarz with weights $b_k=\binom nk4^k$ now yields
$$
D_n^2
\le \left(\sum_{k=0}^n b_k\right)
     \left(\sum_{k=0}^n \frac{b_k}{k+1}\right)
=5^n\,\frac{5^{n+1}-1}{4(n+1)}.
$$
Here the last equality uses $\binom nk/(k+1)=\binom{n+1}{k+1}/(n+1)$. Dividing by $5^{2n}$ gives the asserted estimate.
