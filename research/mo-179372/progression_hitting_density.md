# Minimum density for hitting prescribed progressions

Let $D$ be a nonempty finite set of positive integers and $k≥1$. A hitting set $H$ in the positive integers meets each $\{a,a+d,\ldots,a+(k-1)d\}$ for $a≥1$ and $d∈D$. Write $δ(k,D)$ for the infimum of the natural densities of hitting sets for which the density exists. The same value is the minimum of the lower asymptotic densities. [Original question, MathOverflow 179372](https://mathoverflow.net/questions/179372)

**For the author's six-term example with $D=\{1,2,3\}$, the optimum is $1/5$.** The multiples of five attain it. The source exhibited density $3/8$. The proof below gives an exact formula by a finite computation for arbitrary $k,D$, and a closed form for a family including the six-term example.

## Finite computation for arbitrary steps

Set $L=(k-1)\max D$. Use all $2^L$ binary words of length $L$ as vertices. From a word $u$, append a bit $b$ and retain the last $L$ bits as the next vertex. Keep the edge precisely when, for every $d∈D$, at least one of the bits at offsets $0,d,…,(k-1)d$ backwards from the appended bit is one. Give the edge weight $b$. For $L=0$ this gives one vertex with an allowed loop of weight one.

Then $δ(k,D)$ is the minimum, over the simple directed cycles, of the sum of edge weights divided by the cycle length. In particular it is rational and attained by a periodic set of period at most $2^L$. Bollobás, Janson and Riordan use the same binary states and minimum cycle mean for covering the integers with translates of one finite set. For a finite family of progression shapes we intersect their allowed edge sets. [Theorem 5.1 and its period bound](https://arxiv.org/abs/0910.3815)

A related periodicity theorem for integer distance graphs was proved by Carraher, Galvin, Hartke, Radcliffe and Stolee. Their case of forbidden differences corresponds by complementation to $k=2$. [State graph lemma and periodicity theorem](https://arxiv.org/abs/1401.7183)

Indeed, the all-ones loop ensures that the minimum cycle mean $μ$ exists. After reading its first $L$ bits, each hitting set gives a walk. Delete simple closed subwalks from a finite walk until a simple path remains. Each removed cycle has weight at least $μ$ times its length, while the remaining path has length at most $2^L-1$ and nonnegative weight. Thus even the lower density is at least $μ$. Conversely, repeat a minimizing cycle in both directions. After $L$ transitions the most recently appended $L$ bits determine the state, including when the cycle is shorter than $L$. Every ending progression is therefore checked on an edge of the repeated cycle. Its positive-index bit sequence is a hitting set of density $μ$.

## A closed form for even lengths

Suppose $k≥4$ is even and $1,2∈D$. Then $δ(k,D)≥ 1/(k-1)$. If every $d∈D$ is coprime to $k-1$, equality holds. For even $k≥6$ the coprimality condition is also necessary.

By periodic attainment it suffices for the lower bound to treat a periodic hitting set, extended to the integers. Double its period if necessary to obtain an even period $P$. The gaps between consecutive hits are at most $k$, as all progressions of step one are hit. Within each parity class, consecutive hits have distance at most $2k$, as all progressions of step two are hit. Both parities occur.

Group consecutive hits of the same parity into maximal runs, considered cyclically over a period. For a run of $r$ hits let $E$ be the sum of its internal gaps, and let $b_0,b_1$ be its two boundary gaps. The boundary gaps are odd and hence at most $k-1$. The hits immediately before and after this run are consecutive in the opposite parity class on the integer line. Consequently $b_0+E+b_1≤2k$. This also holds if those two hits coincide modulo $P$, by taking their distinct lifts.

Charge to the run $E+(b_0+b_1)/2$. For $r=1$ the charge is at most $k-1$. For $r≥2$ it is at most
$$
 k+E/2 ≤ (r+1)k/2 ≤ r(k-1),
$$
where the last inequality is $r(k-2)≥ k$. Summing counts each gap exactly once, so $P≤(k-1)|H∩[1,P]|$.

If every allowed step is coprime to $k-1$, any $k-1$ successive terms of such a progression run through all residues modulo $k-1$. Thus the multiples of $k-1$ attain the bound. For even $k≥6$, a run with $r≥2$ gives strict inequality. Equality in a periodic optimizer consequently requires singleton runs and every boundary gap equal to $k-1$. The optimizer is one residue class modulo $k-1$. A step sharing a factor $g>1$ with $k-1$ admits a progression in a different class modulo $g$ that misses this optimizer. Periodic attainment then gives strict inequality for that $D$. Substitution of $k=6, D=\{1,2,3\}$ proves the claimed example.
