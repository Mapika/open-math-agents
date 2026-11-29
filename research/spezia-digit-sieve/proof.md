# The ratio of consecutive counts in Spezia's digit-sum sieve

For the sieve beginning at 2 that keeps an integer if no earlier retained integer divides its digit sum, let $c_b(n)$ count the retained integers with exactly $n$ digits in base $b$. For every fixed integer $b\ge2$,
$$
\lim_{n\to\infty}\frac{c_b(n+1)}{c_b(n)}=b.
$$
In base ten this proves Stefano Spezia's conjecture. [Counting sequence](https://oeis.org/A397047) · [sieve definition](https://oeis.org/A397046) · [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/59743)

Let $R$ be the set of all retained integers and $D$ the set of positive integers divisible by no member of $R$. For $m\ge b$ its digit sum $s_b(m)$ is positive and strictly smaller than $m$. Thus $m$ is retained if and only if $s_b(m)\in D$. All divisors that could exclude it have already been processed.

**An allowed sum near the mean.** Choose any prime $q\mid b$. It is retained: if $q<b$ it is a one-digit prime, and if $q=b$ its digit sum is 1. Each prime $p>q$ with $s_b(p)\equiv0\pmod q$ is therefore rejected. As a positive integer it belongs to $D$, since its only positive divisors are 1 and itself and neither is retained.

The prime digit-sum theorem of Mauduit and Rivat applies because $\gcd(q,b-1)=1$. Primes of the indicated digit-sum class have relative density $1/q$ among the primes. In particular each interval $[x,(1+\delta)x]$ contains such a prime once $x$ is sufficiently large, for each fixed $\delta>0$, by the prime number theorem and subtraction. Hence there are $k_n\in D$ with $k_n/n\to(b-1)/2$; for example take the least such prime at or above $(b-1)n/2$. [Mauduit–Rivat, *Sur un problème de Gelfond*, Theorem 3 (4)](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p04-p.pdf)

**A counting lemma.** Suppose $D$ is any set of digit sums containing integers $k_n$ with $k_n/n\to(b-1)/2$. Among the $b^n$ strings of $n$ digits allowing initial zeros, at least $b^n\exp(-o(n))$ have digit sum in $D$. This remains true if the first digit must be nonzero.

Indeed, fix the first digit to be 1. Among the remaining $n-1$ digits assign each of the $b$ possible values either $\lfloor(n-1)/b\rfloor$ or $\lceil(n-1)/b\rceil$ occurrences, totaling $n-1$. The resulting sum differs from $k_n$ by $o(n)$. Convert that many zeros to ones, or ones to zeros, in the required direction. This is possible for large $n$ since both original counts are asymptotic to $n/b$. The adjusted multiplicities $h_0,\ldots,h_{b-1}$ still satisfy $h_j/n\to1/b$. Stirling's formula gives
$$
 \log\frac{(n-1)!}{\prod_j h_j!}= n\log b-o(n).
$$
All these words have the specified sum $k_n$.

Select an $n$-digit word uniformly from the strings with first digit nonzero. Among its last $n-1$ digits the zero count is binomial with parameters $n-1,1/b$. For every fixed $\varepsilon>0$, the probability of a deviation by more than $\varepsilon n$ from $(n-1)/b$ is exponentially small by the binomial Chernoff bound. Conditioning on the digit sum being in $D$ costs only $\exp(o(n))$ by the lower count. Thus on the uniform conditioned strings the fraction of zeros tends in probability, and in mean by boundedness, to $1/b$.

Write $C(n)$ for the number of such conditioned strings, and let $Z(w)$ be the number of zeros in a string $w$. Insert one zero after any of the $n$ positions in a valid length-$n$ string and mark the newly inserted zero. The resulting length-$(n+1)$ string keeps its first digit and its sum. Conversely every marked zero of every valid length-$(n+1)$ string can be erased, since it cannot be the first digit. Repeated equal digits cause no ambiguity because the position is marked. The exact identity is
$$
   nC(n)=\sum_{w:\ |w|=n+1,\;s_b(w)\in D,\;w_1\ne0} Z(w).
$$
The right side divided by $nC(n+1)$ tends to $1/b$ by the conditional mean. Counts are positive eventually, so $C(n+1)/C(n)\to b$. For the sieve $C(n)=c_b(n)$ at every $n\ge2$, completing the proof.
