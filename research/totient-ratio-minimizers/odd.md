# The lower totient-ratio minimizer is odd

Michael De Vlieger asks whether, for each prime q≥7, every squarefree integer k of greatest prime factor q minimizing the positive gap 1/2−φ(k)/k is odd. The best even candidate is 2q, as the author observes. Its ratio is (q−1)/(2q), and every further odd prime factor decreases that ratio. [A325237](https://oeis.org/A325237) · [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/65466)

Write R=φ(d)/d, where d is odd and squarefree, and suppose R>1/2. Put K=1+1/(2R−1). If all prime factors of d are less than q and K>q, then
$$
rac{q-1}{2q}<Rrac{q-1}{q}<rac12 .
$$
Consequently dq beats every even candidate. Our task is to produce such a d for each q.

Suppose p>K is prime and is absent from d. Appending p multiplies R by 1−1/p, leaves R above 1/2, and changes the threshold to
$$
K'=rac{K(p-1)}{p-K}=K+rac{K(K-1)}{p-K}.
$$
Nagura's theorem supplies a prime in (x,6x/5) for every real x≥25. The integer formulation also suffices by applying it to the floor of x. [Nagura, On the interval containing at least one prime number (1952)](https://www.jstage.jst.go.jp/article/pjab1945/28/4/28_4_177/_article)

For q≥107 start at d=3·7·11, R=120/231 and K=80/3. All its prime factors are less than K, and K≤q/4. While K<q/4, take a prime in (3K/2,9K/5) and append it. The update satisfies 2K<K'<3K since K>5 and K/2<p−K<4K/5. In particular p<K', so all factors remain strictly below the new threshold. Doubling makes the loop finite. Its last value satisfies q/4≤K<3q/4; this also holds if the loop is empty. Now apply Nagura once at K to get K<p<6K/5<q. The final threshold exceeds 6K−5>4K≥q. The resulting odd squarefree product has all its factors below q and has the required totient ratio.

For 7≤q≤13 use d=15, whose R=8/15 gives K=16. For q=17 use d=231, K=80/3. For 19≤q<107 use d=255=3·5·17, K=256. These ranges exhaust all remaining primes. This proves the conjecture.

The argument uses the classical uniform prime-interval theorem as an input. The prime indexing in #65466 is zero-based inside Nat.nth, so 3<n corresponds precisely to q≥7.
