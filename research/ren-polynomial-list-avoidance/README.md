# Polynomial avoidance over a prime field

Michael Ren asked two questions about lists of forbidden values. Does a polynomial of degree at most the list size always avoid them? Is that bound the least possible for every prime and list size? The answers are **yes** and **no**, respectively. [Original question](https://mathoverflow.net/questions/498708)

For each prime $p$, assign $d<p$ forbidden field elements at each input. There is a polynomial over $\mathbb F_p$ of degree at most $d$ which avoids every forbidden list. At any one input, its value may be prescribed arbitrarily among the allowed choices. The proof evaluates the coefficient in Ren's moment-polynomial approach using a finite-field Euler product. [Existence proof (PDF)](avoidance.pdf) · [TeX source](avoidance.tex)

For every sufficiently large prime, already $d=p-3$ gives a counterexample to the proposed universal optimality. Every family of three allowed values per input admits a selection of degree at most $p-4$. More generally, for each fixed $k\ge2$, degree at most $p-1-k$ suffices for all sufficiently large primes depending on $k$. The proof applies Nguyen and Vu's characterization of incomplete sequences to weighted Vandermonde vectors and covers a one-dimensional quotient using Cauchy–Davenport. Determining the exact minimum degree for each $(p,d)$ remains open. [Sharpness proof (PDF)](three-list-sharpness.pdf) · [TeX source](three-list-sharpness.tex) · [Nguyen and Vu, Theorem 1.2](https://doi.org/10.1016/j.jcta.2011.06.012)

Both written arguments underwent independent internal review. The Lean files verify components of the existence argument. The Python checker tests finite-field identities and small sharpness examples. [Checker](check.py)
