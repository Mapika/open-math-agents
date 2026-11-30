# Testing Morley's cycle-frequency conjecture with a bound on the periods

Geoffrey H. Morley asks whether primitive positive cycles with the same odd parameter $k>1$ always have the same proportion of odd terms in the map $x\mapsto x/2$ for even $x$ and $x\mapsto (3x-k)/2$ for odd $x$. This is the question formalized by Sudharsan Rajendiran in [LeftToSolve #81068](https://github.com/lefttosolve2/open-math-agents/pull/81068). [OEIS A226625](https://oeis.org/A226625)

The finite test below bounds the two minimal periods. It covers every parameter and starting value in that range. A cycle has signature $(n,m)$ if its minimal period is $n$ and exactly $m$ of those terms are odd. We use the classical rational parity-vector denominator identity from [Lagarias, *The set of rational cycles for the 3x+1 problem*](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf). The comparison with that identity is through $-x/k$. Eldar Sultanow’s 30 November 2026 revision reports 1,296 primitive cycles within the joint bounds $|c|\le1000$ and word length at most 66. [*Same Shadows, Different Forests: Cycles and Basin Densities of Collatz-Type Maps*, v4](https://doi.org/10.20944/preprints202610.2552.v4)

Let $x$ be the minimum of a primitive cycle at $k>1$. An even minimum would decrease, so $x$ is odd. At an odd minimum with $x\le k$, the next value is at most $x$. Equality forces $x=k$, contradicting primitivity. Thus $x>k$. An all-odd cycle above $k$ would strictly increase. Consequently $1\le m<n$. Multiplying the ratios of consecutive positive terms around the cycle gives
$$
2^n=\prod_{y\text{ odd on the cycle}}(3-k/y)\ge (3-k/x)^m.
$$
In particular $D(n,m)=3^m-2^n>0$. Iterating the map modulo $k$ gives $2^n x\equiv3^m x\pmod{k}$. Since $x$ is coprime to $k$, $k\mid D(n,m)$. The Lean file proves this last congruence and a further determinant restriction directly for the registered word counts.

Take any two signatures with unequal proportions and set $g=\gcd(D(n,m),D(N,M))$. Any common primitive parameter $k$ divides $g$. Both $g$ and $g/k$ are odd. Multiplying each term of either cycle by $g/k$ thus preserves the parity at every step and turns it into a cycle of the same minimal period for the map with parameter $g$. Conversely an observed positive cycle at $g$ returns to its primitive parameter by dividing every entry and $g$ by $\gcd(x,g)$. Indeed $3\nmid g$, since each $D$ is nonzero modulo 3, and $2\nmid g$; both branches preserve this gcd. This reduction distinguishes primitive denominators even when two different cycles are visible at the same auxiliary $g$.

For every such pair of signatures with periods at most $B$, the Python program records both signatures at their common $g>1$. For a recorded $(n,m)$ its largest possible lifted minimum is bounded by the largest integer $s\ge g$ satisfying $(3s-g)^m\le 2^ns^m$. Such $s$ form an initial interval since $3-g/s$ increases and tends to $3>2^{n/m}$. An exponential search followed by integer bisection finds its upper endpoint. At each $g$, we test every odd minimum from $g+2$ through the maximum of all these upper endpoints. The orbit can stop at the first smaller value. A return to its starting value within $B$ steps gives its minimal period and number of odd terms. The program compares its reduced frequency against every earlier frequency at the same reduced parameter. Unsigned 128-bit arithmetic is checked before each multiplication by three; the run aborts if the bound is exceeded.

For $B=100$ there are 578 auxiliary parameters, at most 21,482,755. Testing 63,723,679 possible minima finds 2,115 cycle returns with multiplicity over 95 reduced parameters and no unequal frequencies. The other signatures were excluded by divisibility before searching.

To repeat, run the following in this directory.

```sh
c++ -O3 -std=c++17 check.cpp -o check
python3 census.py 100 >parameters
./check 100 <parameters
```

This proves agreement for any pair of primitive cycles with periods at most 100. No cutoff on the pair's common parameter or its elements is imposed in the statement.
