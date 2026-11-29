# The shortest binary overlap-free word with a prescribed number of periods

For every integer $n\ge4$, the shortest binary overlap-free word with exactly $n$ periods has length
$$
\frac{17\cdot4^{n-3}+4}{6}.
$$
The convention counts the full length as a period. This resolves [Jeffrey Shallit's A334811](https://oeis.org/A334811) and Remark 21 of [Gabric, Rampersad and Shallit](https://arxiv.org/abs/2005.11718). Their Lemma 18 and Corollary 19 supply the extremal candidates and the upper bound. We prove the matching lower bound for arbitrary words by a finite system of inequalities. The desubstitution uses the classical binary Thue–Morse morphism $\mu(0)=01$, $\mu(1)=10$, familiar from the [Restivo–Salemi theory of overlap-free words](https://doi.org/10.4153/S0008414X23000342).

Write $b(W)$ for the number of **nonempty proper borders** of a word, meaning lengths for which its prefix and suffix agree. The number of periods in the statement is $b(W)+1$ for a nonempty word. An overlap is a factor of length $2p+1$ and period $p\ge1$. For the induction use the class $\mathcal C$ of words whose proper factors contain no overlap. A word in $\mathcal C$ is either overlap-free (type 0) or is itself an overlap (type 1).

## Desubstitution or an explicit boundary case

Let $W\in\mathcal C$ have length at least 27. Call a pair of consecutive equal letters a double. If all doubles start at positions of a single parity, one can pair the letters at the other parity, so that every complete pair is 01 or 10. Add a complementary bit at either end as needed to complete the end pairs. Thus
$$
W=\operatorname{trim}_{l,r}\mu(Y),\qquad l,r\in\{0,1\},\qquad |W|=2|Y|-l-r.
$$
A word without doubles also admits this construction. The shorter $Y$ belongs to $\mathcal C$. Indeed, if a proper factor of $Y$ is an overlap of length $2p+1$, its image has length $4p+2$ and period $2p$. As the factor is proper, trimming removes at most one of its bits. At least one overlap of length $4p+1$ survives, and it is proper in $W$ since $|W|\ge2(2p+1)$. This is impossible.

If doubles start at both parities, take consecutive double starts at odd distance $d$. The letters from just after the first start up to the second start form an alternating word of length $d$. Hence $d\le4$, since five alternating letters are an overlap. Distance 1 would give three equal letters. Distance 3 gives 00100 or 11011. Such a factor must occur at an absolute end. Otherwise its two neighbours are forced by avoidance of triples, giving 1001001 or its complement, an overlap. No border of length at least 6 can occur, because a copy of the end factor in the matching border at the other end would be strictly internal. Consequently $b(W)$ is determined by its first and last five letters. Moreover $W$ has type 0, since a whole overlap of length at least 27 has a border longer than five. This case is covered by the long-word seed bound 27 below.

## How the border count changes

Denote the parent length by $M$, the child length by $2M-k$, and set $k=l+r$. In this paragraph assume both words are in $\mathcal C$, $M\ge10$. An even period $2q$ strictly between zero and the child length corresponds to period $q$ of the parent. Forward preservation follows from the uniform morphism. Conversely, compare any parent letters in positions $i$ and $i+q$. At least one of their corresponding bit positions in the image survives in both blocks. The only possible exception would be the first and last blocks with both ends trimmed and $q=M-1$, which would give period equal to the whole child length. Either bit determines its parent letter. Thus every nonempty proper parent border of length $j$ contributes a child border of length $2j-k$, except when $k=2$ and $j=1$, when this length vanishes.

For an odd period the corresponding border has no double. A double would recur offset by the odd period, although every double in a trimmed morphic image starts at the same parity. The border must therefore be alternating of length at most four, since it is a proper factor of a word of $\mathcal C$. Counting all actual matches of lengths $1\le j\le4$ with $j\not\equiv k\pmod2$ gives exactly the remaining proper borders. These tests need only the first and last five letters of the parent, as do the first and last five letters of the child.

A type-0 parent only has type-0 children, by Thue's classical theorem that $\mu$ preserves overlap-freeness (used also in Gabric–Rampersad–Shallit, Corollary 19). A type-1 parent of length $2p+1$ has image of length $4p+2$ and period $2p$. Zero trims leave a proper overlap and are impossible. One trim leaves an overlap comprising the entire child. Two trims leave a child of even length, which, if in $\mathcal C$, must have type 0. These are all the transitions needed. Allowing a transition that never occurs for a particular parent can only strengthen the certificate requirements.

## Exhaustive lower-bound certificate

A state $s$ consists of the first and last five letters and the type. Simultaneous complementation normalizes the initial bit to 0. The companion program [certificate.py](certificate.py) uses only Python's standard library and integer arithmetic. It checks the following inductive assertion: at state $s$ and border count $b$, a word must have length at least $F_s(b)$; the value $+\infty$ means that such a word cannot occur.

* For lengths 10 through 26 enumerate all binary words up to complementation, stopping extension as soon as an overlap occurs. A terminal word is included if both its one-bit truncations are overlap-free. This enumerates all words in $\mathcal C$ in the range. The shorter overlap-free words are directly checked against the target bound when $b\ge3$.
* For a longer word that fails the parity condition for doubles, enter a seed of lower bound 27 for every pair of overlap-free five-letter ends with one of them 00100 or 11011. Use type 0 and the count of matching end lengths from 1 through 5. Other longer words reduce to a parent of length at least 14 and strictly smaller than their own.
* For each state and pair of trims let $t$ be the computed child state and $g$ the change in border count calculated above. The certificate checks $F_t(b+g)\le2F_s(b)-k$ whenever $F_s(b)$ is finite and $b+g\ge0$. Every seed must have finite $F$ at most its length lower bound. Induction on the genuine word length now proves the assertion.
* For every type-0 state and $b\ge3$ the certificate checks
$$
F_s(b)\ \ge\ T(b):=\frac{17\cdot4^{b-2}+4}{6}.
$$

Here is how the finite calculation covers unbounded $b$. The 28 bounded relaxation sweeps merely generate proposed table entries. For $b=0,\ldots,4$ use the associated entry. For $b\ge5$ a state either has no admissible counts there, or its candidate bound is
$$
F_s(b)=\big((C-A)4^{b-5}+4A-C\big)/3,
$$
where $A,C$ are its entries for 5 and 6 (the program verifies that they are either both present or both absent). No optimality assumption about the relaxation enters the proof. The seed, transition and target inequalities above are checked directly. In each check the program takes the slack, with skipped cases only when the relevant parent or target bound is infinite as specified in the code. A finite parent is required to have a finite destination for every eligible transition. The transition gains satisfy $g\ge-1$. For $b\ge8$, finiteness of the bounds involved is constant and every finite slack is of the form $u4^{b-8}+v$. Nonnegativity at 8 and a nonnegative difference between 9 and 8 suffice for all larger indices. Values below 8 are checked individually, as is closure of the finite state set under all transitions. Running the file gives 169 seed entries, 112 states and 434 labelled transitions.

## Attainment and exactness

Start with $W_3=001001100100$, which is overlap-free and has borders of lengths 1, 2 and 5. The published construction forms $W_{b+1}$ by removing the two outer letters of $\mu^2(W_b)$, one on each end. Each word starts and ends with the same bit, so the next word again has a one-letter border. Every previous border of length $j$ gives one of length $4j-2$, distinct from the new singleton. Overlap-freeness follows from Thue's theorem. Its length satisfies $L_3=12$ and $L_{b+1}=4L_b-2$, hence $L_b=T(b)$. There are at least $b$ nonempty proper borders. Because $T$ is strictly increasing, the proved lower bound excludes even one additional border at length $T(b)$. Each extremal candidate therefore has exactly the requested number of periods, and the lower and upper bounds agree.
