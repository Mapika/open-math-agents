# Size of the error term for A259762

For Schoenfield’s sequence let \(N=2^{n-1}\). The difference between \(eN\) and the exact minimum has order \(\sqrt N\):
\[
eN-a(n)=\Theta(\sqrt N).
\]
We use the notation and recurrence in [the limit proof](limit.md). Put \(m=n-1\), \(t=\lfloor m/2\rfloor\), \(q=2^{m-t}\) and \(r=2^t\). Thus \(N=rq\) and \(r\le q\le2r\).

The lower bound from the limit proof is \(a(n)\ge N(1-1/r)(1+1/(q-1))^{q-1}\). Using \(\log(1+u)\ge u-u^2/2\) and \(e^{-v}\ge1-v\) gives \(a(n)\ge eN (1-1/r)(1-1/(2(q-1)))\). This bounds the deficit by a fixed multiple of \(\sqrt N\).

For the other direction take the integer starting value \(x=N\). For \(0\le i\le t\) one has \(d_i=2^i-1\) exactly, since at each of the preceding steps \(d_j^2<N\). From index \(t\), the upper iteration of \((b_i+1)/x\) gives
\[
 a(n)+1\le N(1+1/q)^q.
\]
For \(q\ge2\), the alternating Taylor bound yields \(q\log(1+1/q)\le1-1/(2q)+1/(3q^2)\le1-1/(3q)\). Hence \(eN-a(n)\ge eN(1-e^{-1/(3q)})\ge eN/(6q)\), using \(1-e^{-v}\ge v/2\) on \([0,1]\). Since \(N/q=r\ge\sqrt{N/2}\), the two bounds give the stated order of growth.
