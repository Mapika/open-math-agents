# Arbitrarily many preimages for iterated decimal digit sums

Let \(S(n)\) denote the decimal digit sum. Let \(f(n)\) add \(n\) and its successive digit sums through the first one-digit value, inclusive. Thus \(f(n)=n\) for \(0\le n<10\) and \(f(n)=n+f(S(n))\) for \(n\ge10\).

**Theorem.** For every positive integer \(m\) there exists a positive integer \(y\) with at least \(m\) distinct positive preimages under \(f\). Consequently [Starodubtsev’s sequence of record positions](https://oeis.org/A309393) is infinite.

Kaprekar’s junction numbers concern the one-step transformation \(n\mapsto n+S(n)\). Alekseyev and Sloane derived recurrences for its preimage counts. For the iterated map we use a digit sum chosen to reach a one-digit value in two more steps, which gives every residue we need modulo nine. [Alekseyev and Sloane](https://arxiv.org/abs/2112.14365)

For \(s\ge0\), define \(G_s(u)=u+f(s+S(u))\). Suppose \(s\ge1\) and a finite nonempty set \(U\) satisfies \(G_s(u)=r\) for every \(u\in U\). We will construct a fiber of \(G_{s-1}\) with at least \(|U|+1\) elements, all at least ten.

Choose \(b\in\{10,\ldots,18\}\) with \(4b\equiv s+r\pmod9\). These nine choices give all residues. For each integer \(j\ge1\), take
\[
 e=(10(b-9)+9)10^j.
\]
It has digit sum \(b\), and \(S(b)\) is a single digit. Hence \(f(e)=e+b+S(b)\) and \(e+f(e)\equiv4b\pmod9\). Put
\[
 k=f(e)-r,\qquad H=\frac{e+S(k-1)-s+1}{9}.
\]
Take \(j\) sufficiently large for \(k\ge1\). Since \(S(k-1)\equiv k-1\pmod9\), the numerator defining \(H\) is divisible by nine. Also \(H\ge(e-s+1)/9\) and \(k=e+b+S(b)-r\) grows only linearly with \(e\). We may thus choose \(j\) so large that \(H\) is positive and \(N=10^H>\max(U\cup\{k+10\})\).

For each \(u\in U\), the digit sum of \(N+u\) is \(1+S(u)\). Therefore \(G_{s-1}(N+u)=N+r\). On the other side of \(N\), the \(H\) digits of \(N-k=(10^H-1)-(k-1)\) are the nines' complements of the padded digits of \(k-1\). Thus
\[
 (s-1)+S(N-k)=s-1+9H-S(k-1)=e.
\]
It follows that \(G_{s-1}(N-k)=N-k+f(e)=N+r\). This extra input is smaller than \(N\), whereas every translated input is at least \(N\). All are at least ten. This proves the enlargement.

Start with any positive parameter \(s=m\) and \(U=\{0\}\), which is contained in the fiber at \(r=f(m)\). Apply the enlargement \(m\) times. The resulting fiber of \(G_0\) has at least \(m+1\) distinct inputs, all at least ten. On those inputs \(G_0=f\), proving unbounded multiplicity. Finally every individual fiber is finite since \(f(x)\ge x\). An unbounded sequence of finite preimage counts has infinitely many strict running records.
