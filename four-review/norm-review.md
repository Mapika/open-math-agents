# Independent fixed-norm audit for Boyd’s S(4,15)

30 November 2026. **PASS, partial.** For the literal upper-rounding sequence $u_0=4$, $u_1=15$, $u_{n+2}=\lfloor u_{n+1}^2/u_n\rfloor+1$, put $a=u_{6000}$ and $b=u_{6001}$. The closed interval $I=[b/a,(b+1)/a]$ excludes all Pisot numbers whose absolute algebraic norm is 2 or 3, in every degree. Its only possible Pisot numbers are units. This is an internal computational and written review. The certificate uses python-flint 0.8.0 with assertions enabled.

## Interval and scope

For $r_n=u_{n+1}/u_n$, the exact update gives $0<r_{n+1}-r_n\le1/u_{n+1}$. Since all ratios are at least $15/4$, the increase from $r_n$ through the tail is at most $4/(11u_n)$. Hence the limiting ratio lies in $I$. If $\theta\in I$ is Pisot then $0<|N(\theta)|\le\theta<3.8116$ by the conjugate product. The two exclusions thus force $|N(\theta)|=1$. The argument imposes no degree or recurrence-onset bound. Boyd’s 1993 paper identifies this seed; the integer Taylor coefficient method for Pisot intervals is due to Dufresnoy, Pisot and Boyd. Our positive-real moment calculation is a new run of the independent S(3,8) method in `../tree-review`. [Boyd's 1993 paper](https://doi.org/10.1093/oso/9780198536680.003.0025) · [Boyd’s interval algorithm](https://doi.org/10.1090/S0025-5718-1978-0491587-8)

## Principal objections

1. A fixed depth, a changing orbit length in a precision retry, or an unfinished partition could turn the reported numerical result into a finite observation about an unspecified interval. Our verifier calculates $a,b$ by exactly 6,000 Python integer divisions, once per invocation, and rounds both reciprocal rational endpoints outward on the $2^{-9600}$ grid. Each run verifies that the dyadic grid endpoints are consecutive. Precision changes, if required, are made on this same fixed dyadic interval. The moment enumeration visits **every** accepted branch. `stop` is used exclusively to split the independent work, the depth-512 assertion aborts on contact, and successful output requires every dispatched subtree to return. All 1,311 norm-two and 13 norm-three subtrees at length eight completed at 900-bit precision. No branch met the assertion. A degree assumption would not justify ruling out longer prefixes, but exhaustion does.
2. A reciprocal cancellation or a boundary parameter of modulus one could evade a strict Schur test. For a minimal polynomial $P$, its reverse $P^*(z)=z^{\deg P}P(1/z)$ has constant coefficient one. Shared factors force proportionality, and comparing leading and constant coefficients would give $P(0)^2=1$. This excludes cancellation for both norms. The signed quotient $f=\pm P/P^*$ has integral Taylor coefficients and $f(0)=|N(\theta)|$. The function $g=(p-z)f/(1-pz)$ with $p=1/\theta$ is analytic throughout the closed unit disk, has boundary modulus one, and has $0<g(0)<1$. At every later prefix the program enumerates the closed covariance interval and aborts on an indeterminate endpoint. Every accepted parameter was strictly interior. Consequently both endpoints of $I$ and all terminating expansions are covered.

## Independent method

Set $H=(1+g)/(1-g)=c_0+2\sum_{j\ge1}c_jz^j$. The real part is positive in the open disk, so the real symmetric Toeplitz matrices $[c_{|i-j|}]$ are positive semidefinite. This follows by integrating the squared modulus of a polynomial against $\Re H(re^{it})$ and letting $r\uparrow1$. Given $c_1,\ldots,c_{n-1}$, the predictor weights $w_1,\ldots,w_{n-1}$ for one endpoint from its intervening coordinates have a residual variance $V$. Time reversal gives the same variance for the other endpoint. Cauchy–Schwarz bounds the residual covariance by $|c_n-\sum_j w_jc_{n-j}|\le V$. The signed normalized covariance $t$ updates the predictor to $(w_j-tw_{n-j})_{j<n},t$ and variance to $V(1-t^2)$, from the elementary rank-one projection on the extra residual. The initial weights are empty and $V=c_0$.

For $M=1/(1-g)$, $M_0=1/(1-pf_0)$ and $[z^n]M=c_n$ for $n\ge1$. Since $g_n=p f_n+p g_{n-1}-f_{n-1}$, coefficient multiplication in $(1-g)M=1$ makes $c_n$ affine in the candidate integer $f_n$ with strictly positive slope $pM_0^2$. The program determines the whole closed range of possible integers using outward lower/upper endpoints. Both norms exceed one so the (1,0) equality exception from the unit-norm computation is irrelevant. The submitted Schur matrix recursion follows the same determinant argument as `../tree/pisot.md`. The computation here uses only the Toeplitz necessary conditions.

| Absolute norm | Nonempty prefixes including empty | Longest nonempty | Count there | First empty |
|---|---:|---:|---:|---:|
| 2 | 1,241,293 | 106 | 1 | 107 |
| 3 | 351 | 59 | 1 | 60 |

The norm-three submitted checker replays byte-identically against its submitted log, and all its per-length counts agree with the moment calculation. The norm-two moment calculation establishes its result independently of the submitted partition script. To reproduce, execute `python moments.py 2` and `python moments.py 3 --workers 2` using python-flint.

| File | SHA-256 |
|---|---|
| Submitted `four/norm.md` (norm-three version) | `42f73d5d4d35ee71e80ec102b0bcd52d9235e43e6697e7fd24c7b9cfa2c2d58b` |
| Submitted `four/norm3.py` | `a42b21d8777630995125be73212b9d11d84271d69ab8446b66a17ac90a832443` |
| `authors-replay.log` | `ae6f6227d002301da1439ddaf4b8cdfee9068ab813a7652d6807a596913e5100` |
| Independent `moments.py` | `e5854962b9b5a4c1e6c87308a43de21d1b5c496a0829099b1222d3d1f4f324f9` |
| Independent `norm2.log` | `32bf00fbf40ad8161549558209705feb8ea72978a62375b26161494fce2cf158` |
| Independent `norm3.log` | `13b3435b1351d3313599e47ce7a37eab12d37f45353d349a9f9f3b73d6491cd7` |

## Final submitted two-norm certificate

The frozen combined `four/nonunit.md` (`5d3e18e65e0a3f58a45dc9ca3c807ac6968bedebb6b87902eaf67f483462c564`) and `four/nonunit.py` (`1f3ed5cdc2f83e8675b85bbf6d8f2c48361a487ed35b1dd7f3cad4e143fb436c`) pass. The combined verifier uses exactly 6,000 orbit updates at each precision, a unique and complete length-ten partition, an aborting depth guard, and a final check on both totals and maximum lengths. An independent 48-worker execution reproduced the original log byte-for-byte (`combined-replay.log`, SHA-256 `5b46a215d69c2665a64a7ea5aaa13cc13385ea8b3562e7f8c552a8c5a6569467`). Every per-length count for both norms equals the independent Toeplitz counts. Together with the family theorem on recurrence, this gives the claimed implication for any eventual homogeneous rational constant-coefficient recurrence.
