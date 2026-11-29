# Prime Kaprekar numbers at split widths divisible by three

For a decimal Kaprekar split of a prime \(p\), write \(p^2=A10^m+B\) and \(p=A+B\), with \(0\le B<10^m\) and \(m\ge1\). **The width \(m\) cannot be divisible by three.** This removes an infinite class of potential exceptions to Gupta's conjecture that all decimal Kaprekar primes are repunits. Van Delden and Vantieghem had given the prime cofactor criterion and the repunit converse, and an independent software writeup rules out every even width. The prime classification at the remaining widths is open. [Original discussion](https://www.primepuzzles.net/puzzles/puzz_837.htm) · [Open follow-up](https://www.primepuzzles.net/puzzles/puzz_838.htm) · [Even widths and primitive factors](https://github.com/basvandorst/praime/blob/main/writeup/838.md) · [OEIS A350755](https://oeis.org/A350755)

The argument gives a sharp result for a split at any integer base \(x^3\) with \(x\ge5\). A prime \(p\) can have such a split, with both parts positive, exactly when
\[
x\equiv 7\pmod 9,\qquad p=(x^2+x+1)/3.
\]
For instance \(x=7\) gives \(19^2=343+18\) with \(1+18=19\).

For necessity, the two equations give \(p(p-1)=A(x^3-1)\). Both parts are positive, so \(0<A<p\), and primality forces \(x^3-1=ps\) for some \(s\ge1\), with \(p=1+As\). In particular \(s<p\). A decimal split at \(x=10^d\) always has both parts positive: if the right part is zero then \(p=x^3\), and if the left part is zero then \(p^2=p\).

Put \(y=x-1\ge4\) and \(F=y^2+3y+3\). Since \(ps=yF\) and \(s<p\), we have \(p>y\). Thus \(p\mid F\). Write \(F=ph\), giving \(s=yh\). If \(h\ge y\), then \(p>s\ge y^2\) and \(F>y^3\), whereas \(y^2+3y+3<y^3\) for \(y\ge4\). Therefore \(0<h<y\). Reducing \(F=ph\) modulo \(y\), using \(p=1+Ayh\), gives \(h\equiv3\pmod y\). Hence \(h=3\), \(p=F/3\) and
\[
y^2+3y+3=3(1+3Ay),\qquad y+3=9A.
\]
This gives \(x\equiv7\pmod9\). Conversely, for any \(x\) and prime \(p\) meeting the two displayed conditions, take \(A=(x+2)/9\), \(s=3(x-1)\), and \(B=p-A\). Then \(x^3-1=ps\), \(p-1=As\), and \(0<B<x^3\). These identities give \(p^2=Ax^3+B\). For a decimal width \(m=3d\) we have \(x=10^d\equiv1\pmod9\), proving the claim.
