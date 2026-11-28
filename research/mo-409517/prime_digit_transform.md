# Positivity of a prime-base digit transform

MathOverflow user231922 asks whether his signed binomial-support transform is strictly positive at every index in each prime base. Maciej Ulas’s comment further predicts its exact level set at 1. Both statements hold. [Question and comment, MathOverflow 409517](https://mathoverflow.net/questions/409517)

Fix a prime $p$. For $n\ge0$ let $w(n)$ be its base-$p$ digit sum. Put $a(0)=1$, $a(n)=(1+w(n))a(\lfloor n/p\rfloor)$ for $n>0$, and write the source transform as
$$
b(n)=\sum_{\substack{0\le k\le n\\p\nmid\binom nk}}
 (-1)^{w(n)-w(k)}a(k).
$$
Then $b(n)\ge1$, with equality precisely at $n=(p^s-1)/(p-1)$ for $s\ge0$.

For $n>0$ write $n=\sum_{i=0}^{r-1}d_i p^i$ with $d_{r-1}>0$. By Lucas's congruence the summation indices are exactly the digit vectors $0\le x_i\le d_i$. Recursing on the definition, with leading zero digits allowed, gives the following polynomial for $a(k)$:
$$
P(x)=\prod_{i=0}^{r-1}(1+x_i+\cdots+x_{r-1}).
$$
Apply in each variable $x_i$ the linear functional $L_{d_i}(f)=\sum_{j=0}^{d_i}(-1)^{d_i-j}f(j)$. The product of these functionals sends $P$ to $b(n)$.

For $h\ge0$, $L_d(x^h)\ge0$. Pair the summands downwards starting at $d$, using $j^h-(j-1)^h\ge0$ for $j>0$ and treating $x^0$ as the constant polynomial 1. Any unpaired term at zero is nonnegative. Therefore the product functional is nonnegative on every polynomial with nonnegative coefficients. Expanding each factor shows that $P$ coefficientwise dominates $Q=\prod_i(1+x_i)$. Since $L_d(1+x)=1+\lfloor d/2\rfloor$, we obtain
$$
b(n)\ge \prod_i (1+\lfloor d_i/2\rfloor)\ge1.
$$

Equality forces every digit to be 0 or 1. If a zero occurs in position $j$, choose a higher position $h$ with $d_h=1$. In the expansion of $P$, choose $x_h$ from factor $j$, choose $x_i$ from each factor $i$ with $d_i=1$, and choose 1 elsewhere. This additional monomial contains $x_h^2$ and hence lies outside $Q$. Its product functional is 1 since $L_1(x^t)=1$ for every positive $t$ and $L_0(1)=1$. Thus an internal or trailing zero forces strict inequality.

When every digit is 1, the functional annihilates every monomial missing any variable. As $P$ has degree at most $r$, the only possible survivor is $x_0\cdots x_{r-1}$. Its coefficient is 1. Only factor 0 supplies $x_0$, after which only factor 1 remains available to supply $x_1$, and this continues up to the last factor. Hence $b(n)=1$. The empty digit string gives $b(0)=1$ directly.

The separate conjecture about composite bases $2(2k+1)$ and the first negative index is open in this argument. The binary sequence has a classical permutation interpretation credited to Ehrenborg and Steingrímsson in [OEIS A329369](https://oeis.org/A329369). For the digitwise binomial congruence see [Lucas's theorem](https://arxiv.org/abs/1409.3820).
