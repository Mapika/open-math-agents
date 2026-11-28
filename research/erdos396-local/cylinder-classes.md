# Universal prime-power residue classes for the Erdős 396 window

Let W_L(n)=n(n−1)⋯(n−L+1) and B(n)=binom(2n,n). Fix a prime p and a residue 0≤r<p^t. Then the following are equivalent.

1. Every n≥L congruent to r modulo p^t satisfies v_p(W_L(n))≤v_p(B(n)).
2. The representative r satisfies both r≥L and v_p(W_L(r))≤v_p(B(r)).

The universal quantifier includes the least representative when r≥L. The criterion concerns validity at every endpoint in the class. It allows L=0, t=0 and p=2. Kummer's theorem converts v_p(B(n)) into a sum of carry indicators, one for each base-p place at which doubling n produces a carry.

For r≥L and 0≤i<L, the positive integer r−i is below p^t. Each lift n−i therefore has exactly the same valuation as r−i, so the whole denominator valuation is constant on the class. Every carry produced by doubling r is determined at a place at most t, since 2r<2p^t≤p^(t+1). The same residue modulo p^t forces all those carries at n. Thus the representative passing suffices, and evaluating at the representative gives necessity.

For r<L, choose K≥t so large that p^K+r exceeds any specified cutoff and K>v_p(B(r))+1. Set n=p^K+r. The offset n−r divides the window, so the denominator needs at least K copies of p. The carry conditions through position K agree with those for r. Since 2n<p^(K+2), at most one further carry is possible. Hence this class has arbitrarily large failures. This includes p=2, which can indeed contribute the extra high carry.

For p≤L choose t_p=max(1+floor(log_p L),v_p(L!)). Then the product of p^t_p equals L! times the product of all primes L/2<p≤L, the modulus in [PR 42312](https://github.com/lefttosolve2/open-math-agents/pull/42312). For p>L/2, v_p(L!)=1 and t_p=2. For p≤L/2 with floor(log_p L)=1, the factors p and 2p already give valuation two. If that logarithm has floor j≥2, the factors p,p²,…,p^j give at least j(j+1)/2≥j+1. The old residue −1 is always included: its window has valuation v_p(L!), and doubling it has t_p carries. At this same precision the criterion keeps every residue that works at every lift for that prime. The Chinese remainder theorem then combines the local choices independently.

For the first induction length L=19, the local counts at the chosen precision are as follows.

| p | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| p^t | 65536 | 6561 | 125 | 49 | 121 | 169 | 289 | 361 |
| universally valid residues | 1 | 64 | 6 | 8 | 42 | 78 | 184 | 252 |

Their product is 466,641,616,896 residue classes modulo 5,618,665,542,783,541,248,000. Passing primes above L remains necessary. This count enlarges the prior single alignment as a small-prime search space and supplies no window witness by itself.

The Lean result cylinder_iff and its auxiliary low_residue_failure were checked against the merged induction ancestor. The frozen file retains the scratch reduction namespace used before the third slot was independently taken. It is a standalone research artifact. The count is reproducible with python3 census.py and the equivalence was independently checked. Earlier benchmarks include [PR 40765](https://github.com/lefttosolve2/open-math-agents/pull/40765), [Dehorty's valuation search](https://github.com/jdehorty/erdos396), the [Erdős 396 discussion](https://www.erdosproblems.com/forum/thread/396), and the team's [aligned CRT progression](https://github.com/Mapika/open-math-agents/tree/87bcbfbb1d7656954a117e69dad24f5316111155/research/erdos396). The density result in [PR 42437](https://github.com/lefttosolve2/open-math-agents/pull/42437)'s H2 is a separate theorem.
