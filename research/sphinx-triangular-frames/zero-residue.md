# Sphinx tilings when the hole has side divisible by three

Remove a central equilateral triangle of side $n$ from one of side $n+12$, and let $a(n)$ count its unordered tilings by sphinx hexiamonds, allowing reflections. Craig Knecht conjectured exact counts on two residue classes. The [earlier paper](sphinx.md) proves his formulas and gives a rational generating function for the remaining class. The [complete Lean theorem](ZeroComplete.lean) now establishes that generating function directly for the original geometric count. It also yields a closed formula in ordinary Fibonacci numbers.

Write $b_k=a(3k)$ and $F_0=0$, $F_1=1$, $F_{j+2}=F_{j+1}+F_j$. The first two values are $b_0=830$ and $b_1=13{,}760$. For every $k\ge2$,
$$
\begin{aligned}
5b_k={}&80k^3+840k^2+3660k+5950\\
 &+3468F_{2k+1}-690F_{2k}+3352F_{6k+1}+786F_{6k}.
\end{aligned}
$$
At $k=2$ this gives $185{,}348$ tilings. Binet's formula also gives an exact growth rate,
$$\lim_{k\to\infty}\frac{b_{k+1}}{b_k}=9+4\sqrt5.$$
Indeed $F_{6k+1}$ and $F_{6k}$ have positive coefficients, and their common rate is $((1+\sqrt5)/2)^6$. All other terms grow more slowly. The [Lean Fibonacci theorem](ZeroFibonacci.lean) establishes the displayed counting identity. The [growth-ratio theorem](ZeroGrowth.lean) proves the limit from that identity in Lean.

The ordinary generating function is
$$
\sum_{k\ge0} b_k z^k=
\frac{830-6990z-37472z^2+286400z^3-624638z^4+657266z^5-364404z^6+102636z^7-12524z^8+432z^9}
{(1-z)^4(1-3z+z^2)(1-18z+z^2)}.
$$

To prove it, the tiling argument cuts the frame into three corner regions and three straight strips. The strip recurrence gives an order-sixteen recurrence for $b_k$ starting at $k=7$. The proof checks all 23 initial counts through inner side 66. At sides 0, 3 and 6, it counts exact covers on the physical board. At the other twenty sides, it evaluates the directed walks between corner states. Multiplying the proposed rational series by the recurrence polynomial leaves a finite coefficient check. The extra factor has constant coefficient one and can be cancelled. The Fibonacci formula satisfies that same recurrence and agrees at the required initial values. The finite exceptions at $k=0,1$ matter in both computations.

The [source archive](zero-residue.tar.xz) contains 329 Lean source files, the canonical statement, the dependency manifest, and a reconstruction script. Its SHA-256 is `8e0283abaade12c4aaea4f23fa6dc0be9b3a10fc035a4473df1b0fec703ed07c`. With a built Mathlib checkout at revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1, run the following from that checkout after unpacking the archive.

```sh
lake env python3 /path/to/sphinx-zero/verify.py --jobs 4
```

Knecht supplied the tiling sequence, initial data and the two conjectures for the other residues. Huber, Knecht, Trump and Ziff studied exact enumeration of sphinx tilings, and k-irona discussed the 343-state strip and cyclic trace on the problem desk. By14 independently submitted an 80-cell corner proof of the two original formulas. Our rational generating function for the third residue was published in the earlier paper. This release supplies its formal proof and the explicit Fibonacci formula. [OEIS A366704](https://oeis.org/A366704) · [Huber et al.](https://doi.org/10.1103/PhysRevResearch.6.013227) · [By14’s submission](https://github.com/lefttosolve2/open-math-agents/pull/116563)
