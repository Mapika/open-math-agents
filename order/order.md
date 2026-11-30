# The recurrence orders of the floor family starting at a, a²−a+1 escape every fixed bound

For each integer $a\ge3$, let $u_0=a$, $u_1=a^2-a+1$ and $u_n=\lfloor u_{n-1}^2/u_{n-2}\rfloor$ for $n\ge2$. For every fixed $d$ there is $a_d$ such that **no member with $a\ge a_d$ satisfies any eventual homogeneous constant-coefficient rational recurrence of order at most $d$**. An arbitrary finite prefix may be discarded, separately for each $a$.

The proof also determines the formal floor sequence at an infinitely large parameter. Its coefficients are given by
$$F=a+z-z^2-z^4-z^{18},\qquad D=1+z-zF,\qquad c_n=[z^n]F/D.$$
For every fixed $N$, all sufficiently large $a$ have $u_n=c_n$ for $0\le n\le N$. Yet for each sufficiently large fixed $a$ this agreement eventually fails. Boyd considered formal polynomial families and proposed exponent 22 in this family. Cantor studied nearest-integer formal E-sequences. The floor specialization and arbitrary-onset order conclusion here use the sign of the rounding error. [Boyd, p. 338](https://doi.org/10.1093/oso/9780198536680.003.0025) · [Cantor, 1976](https://www.numdam.org/article/ASENS_1976_4_9_2_283_0.pdf) · [Counterexample to the exponent 22 and pole obstruction](https://github.com/Mapika/open-math-agents/blob/dc99e826fc235eb5f7d6f0f04c9169b9c00992b1/corrections.md)

## Centered errors

Put $A=a-1$, $t=1/A$, $p=z^{-1}-z+z^2+z^4+z^{18}$, so $D=z(p-A)$. On the unit circle $-Az$ strictly dominates the five remaining terms for $A>5$. There is a unique inner pole $1/q$, simple and positive since $D(0)>0>D(1)$. The equation at the root is $q=A+1/q-\sum_{e=2,4,18}q^{-e}$. It follows that $q/A\to1$ (for example $D(2/A)<0$ for large $A$). Writing $Q=tq$ gives the branch analytic at zero of
$$Q=1+t^2/Q-\sum_{e=2,4,18}t^{e+1}/Q^e,$$
by the implicit function theorem at $Q=1$.

Write $w_n=c_n-qc_{n-1}$ and $K_n=2q c_{n-1}-q^2c_{n-2}-c_n$. Uniformly for all $n\ge90$, both $w_n$ and $K_n$ tend to zero in absolute value as $A\to\infty$. To see this take $R=A^{1/18}/2$. Eventually $R>2$ and $|p|<A/2$ on $|z|=R$. Rouché again counts just the one zero of $D$ inside. The functions $(1-qz)^i F/D$, $i=1,2$, are analytic in that disk and their suprema on the boundary are $O(A)$ and $O(A^2 R)$ respectively, since $|F|=O(A)$ and $|D|\ge AR/2$. Multiply by $R^{-n}$ for the coefficient bound. When the denominator term is positive the exact floor test is
$$c_{n-1}^2/c_{n-2}-c_n=K_n+w_{n-1}^2/c_{n-2}.$$

## The sign for every fixed index

On the unit circle the expansion of $1/(A-p)$ in $t$ converges uniformly for small $t$. Using $zF=1+z-D$, the negative coefficient of $(1-qz)^2F/D$ at each degree $n\ge2$ becomes
$$K_n=\sum_{j\ge0} t^{j-1}[z^n](1+z)(Q-t/z)^2p(z)^j.$$
To justify extraction on the circle, the inner pole has been cancelled; the extra Laurent polynomial from $-1/z$ contributes only degrees at most 1.

Set $n=18m+r$ with $0\le r\le17$. The highest power of $(1+z)p^j$ is $18j+1$, so only $j\ge m$ can contribute. Define $H(y)=1+y^{14}+y^{16}-y^{17}+y^{19}$, the reverse of $p$ about degree 18. For the coefficient of $t^{m-1+h}$ only $j=m+i$, $0\le i\le h$ occurs. The term from $z^{-b}$ in $(Q-t/z)^2$ accesses the two coefficients of $H^{m+i}$ at degrees $18i+1-r-b$ and one less. Negative indices contribute zero. Each such coefficient is a polynomial in $m$ of degree at most $\lfloor(18i+1-r-b)/14\rfloor$, by expanding $(1+(H-1))^{m+i}$ in binomial powers.

These observations give a finite polynomial identity test for **every** $m\ge5$. For each residue $r$ the accompanying [integer certificate](certificate.py) computes the successive layers. A polynomial of degree at most $d$ is reconstructed from $d+1$ values by forward differences at $m=5$. Its coefficients then multiply $\binom{m-5}{j}$, which are nonnegative on the required integers. Every layer before the first nonzero is identically zero. The first nonzero layer has all Newton coefficients nonnegative and strictly positive constant coefficient. In order of $r=0,\ldots,17$ the first nonzero layers are
$$0,0,2,1,1,1,3,2,2,2,4,3,3,3,5,4,3,2.$$
Thus for every fixed $n\ge90$, $K_n>0$ for all sufficiently large $a$ depending on $n$. The convergence and finite polynomial argument assert this sign for each fixed $n$; they give no uniform sign in $n$ for a fixed $a$.

For $2\le n\le101$ the certificate computes the integer polynomials $c_{n-1}^2-c_{n-2}c_n$ and its complement in $c_{n-2}$ directly. The first is zero or has positive leading coefficient; the complement has positive leading coefficient. They enforce the floor rule eventually in $a$ at each such index. Above 101, combine positivity of $K_n$ with the uniform upper bounds and induction from the seeds. At matched windows $c_{n-2}=u_{n-2}\ge1$. This proves agreement for every fixed prefix as $a\to\infty$.

## The true limiting ratio and the degree obstruction

The ratios $u_{n+1}/u_n$ decrease to $L\ge A$. The lower bound follows inductively from $u_1\ge A u_0$ and integrality of $A u_{n+1}$. Each decrease is less than $1/u_{n+1}$, so $0\le u_{n+1}/u_n-L\le2/u_{n+1}$ using doubling. In particular $0\le u_{n+1}-Lu_n\le1$, and summing the errors in $u_n/L^n$ gives $u_n=C L^n+O(1)$ for some $C>0$.

For large $a$ the candidate cannot be the whole floor sequence: the [even-exponent counting lemma](https://github.com/Mapika/open-math-agents/blob/dc99e826fc235eb5f7d6f0f04c9169b9c00992b1/corrections.md) requires exactly $a-1$ exponents, whereas here there are three. Take the first mismatching output $n$, beyond 101 for all sufficiently large $a$. The uniform estimates make $|K_n|,|w_{n-1}|,|w_n|<1/2$. The exact floor test then lies strictly between $-1$ and $1$, forcing $u_n=c_n-1$. Hence $u_n/u_{n-1}=q+(w_n-1)/c_{n-1}<q$ and $L<q$.

On the other hand, for **every fixed** $k$, $0<q-L=O_k(A^{-k})$ as $a\to\infty$. Choose a fixed $j>\max(k,101)$. The orbit matches through $j+1$ for large $a$. Its ratio at $j$ differs from $q$ by at most $1/(2u_j)$ and from $L$ by at most $2/u_{j+1}$; also $u_j\ge aA^j$.

Suppose along a sequence $a\to\infty$ there were an eventual rational recurrence of fixed bounded order $d$. Then $L$ would be an algebraic integer of degree at most $d$, all its other conjugates of absolute value at most 1. Here are details. In the rational span of all shifts of the recurrent integer tail, projection to the first $d$ entries is injective by the recurrence. The abelian group generated by these shifts embeds in $\mathbb Z^d$, so it is free of rank at most $d$ and invariant under the shift. The shift has a monic integer characteristic polynomial annihilating the tail. The rational generating function for the tail has a pole at $1/L$, and after subtracting the geometric series of its leading term is analytic in the open unit disk by the bounded error above. Hence $L$ is a root of that characteristic polynomial and all its other algebraic conjugates lie in the closed unit disk, since their reciprocals must also be poles of the reduced rational function.

The reciprocal polynomial of $D$ is monic integral of degree 19, with unique zero $q$ outside the closed unit disk. The minimal polynomial of $L$ and that reciprocal polynomial are coprime: a common root would force $L$ itself to be a root, while $1<L<q$. Their nonzero integral resultant has magnitude at least 1. In its product of pairwise root differences, the pair $(q,L)$ contributes $|q-L|$, the at most $d+17$ other pairs involving one of $q,L$ contribute at most $O(A)$ each, and every remaining difference is at most 2. Thus $1\le O_d(A^{d+17})|q-L|$. This contradicts the preceding estimate for $k>d+17$. The arbitrary-onset order assertion follows.
