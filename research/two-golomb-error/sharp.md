# The exact order of the error in the 2-Golomb sequence

With \(r=\sqrt2-1,\ p=1/r,\ C=(2+\sqrt2)^{1/(2+\sqrt2)}\), let \(a\) be Cloitre's [2-Golomb sequence](https://oeis.org/A088519). Then
\[
 -\infty<\liminf_{n\to\infty}\log n\left(\frac{a(n)}{Cn^r}-1\right)<0
 <\limsup_{n\to\infty}\log n\left(\frac{a(n)}{Cn^r}-1\right)<\infty .
\]
Thus the error is \(O(n^r/\log n)\), and errors of this order occur with both signs. The proof below uses the alternating bands already certified in the [disproof](disproof.md). Vardi and Pétermann–Rémy studied the analogous error problem for ordinary Golomb. The summatory kernel below belongs to the 2-Golomb recurrence. [Vardi](https://doi.org/10.1016/0022-314X(92)90024-J) · [Pétermann, Rémy and Vardi](https://www.numdam.org/item/?id=JTNB_1999__11_1_211_0)

Write \(M(n)=Cn^r,\ K=C^{-p}\), \(e(n)=\log(a(n)/M(n))\). As in the preceding proof, \(B(m)=\sum_{i=1}^m(m+1-i)a(i)\), and the weighted sum with \(a(i)\) replaced by \(M(i)\) lies between \(Km^p\) and \(K(m+2)^p\).

## Uniform upper bound

First \(|e(n)|\le3\) at every positive integer \(n\). Directly check \(n\le2\). In the induction step \(m=a(n)<n\) for \(n\ge3\), since \(B(n-1)\ge n\). We also have \(m\ge2\). By induction and \(B(m-1)<n\le B(m)\),
\[
 e^{-3}K(m-1)^p\le n\le e^3 K(m+2)^p.
\]
The inequalities \(m+2\le3m\), \(m-1\ge m/2\), and \(3r+\log 3<3\) give the claim.

There is an absolute constant \(J\) with the following truncation estimates for \(2\le m\), \(1\le L\le m\). Put \(H(m,L)=1/m+(L/m)^{1+r}\). If all integers \(L\le i\le m\) have \(e(i)\le b\), with \(|b|\le3\), then
\[
 \log(B(m)/(K m^p))\le b+JH(m,L).
\]
If all have \(e(i)\ge b\), the reverse lower bound is \(b-JH(m,L)\). Indeed replacing every term by \(e^bM(i)\) loses in the required direction at most \(O(mL^{1+r})\) from the initial segment \(i<L\), by the uniform bound. On dividing by \(Km^p\) the sum for the comparison function is \(e^b(1+O(1/m))\). Logs are Lipschitz on the fixed range in question: in particular \(B(m)/(Km^p)\ge e^{-3}\), and \(e^b\ge e^{-3}\).

Let \(E(t)=\sup_{n\ge \exp t}|e(n)|\) with \(n\) integral. There are constants \(H_0,H_1>0\) such that for all sufficiently large \(t\)
\[
 E(t)\le r E(rt-H_0\log t)+H_1 t^{-3}.                         \tag{1}
\]
For \(n\ge e^t\) put \(m=a(n)\) and take \(L=m/(\log m)^4\). Use the truncation estimates at both \(m\) and \(m-1\) with this same \(L\); since \(m/(m-1)\le2\), their errors and the change from \(\log(K(m-1)^p)\) to \(\log(Km^p)\) are \(O((\log m)^{-3})\). For large \(n\), \(\log m=r\log n+O(1)\) by comparability. Hence \(\log L=\log m-4\log\log m\ge rt-H_0\log t\) uniformly: the function \(x-4\log x\) is increasing for large \(x\). Now \(e(n)=-r\log(n/(Km^p))\). Sandwich \(n\) by the two endpoints and take the supremum.

To solve (1) set \(P(t)=t+d\log t\) with \(d>H_0/(1-r)\). For \(t'=rt-H_0\log t\),
\(P(t')-rP(t)=(d(1-r)-H_0)\log t+O(1)\). For large \(t\) this is at least a positive multiple of \(\log t\). Thus
\(1/P(t)-r/P(t')\gg \log t/t^2\).
Choose a fixed starting threshold so \(0<t'\le t/2\), with \(P(t')>0\) there, and enlarge \(D\ge1\) to give \(E(s)\le D/P(s)\) on the finite starting interval (beginning at the first \(t'\)). Equation (1) propagates this bound to all larger \(t\) by induction over successively doubled intervals, since the displayed gap absorbs \(H_1t^{-3}\). This proves \(E(t)=O(1/t)\).

## Sharpness for both signs

We strengthen the band-transfer step using logarithmic margins. Suppose on \([L,U]\) all integer indices have \(e(i)\ge\beta\), or all have \(e(i)\le-\beta\), where \(0<\beta\le1\). For \(0<\eta<1/2\) set \(b=LJ_0/(\beta\eta)\) with a sufficiently large absolute \(J_0\). On the interval of integers characterized by
\[
  2e^3 b\le M(n)\le U/(2e^3)
\]
the sign reverses with logarithmic margin \(r\beta(1-\eta)\). To see this, comparability guarantees \(b\le m-1<m\le U\) for \(m=a(n)\), assuming \(L\ge1,\ b\ge2\). The two truncation estimates just proved, together with \(B(m-1)<n\le B(m)\), give the claim by the identity for \(e(n)\). Indeed the errors \(JH(m-1,L),JH(m,L)\) and \(p\log(m/(m-1))\) together are at most \(\beta\eta\) on increasing the fixed \(J_0\). Set the new real endpoints to \(L'=K(2e^3 b)^p,\ U'=K(U/(2e^3))^p\).

Start this sharper iteration at level \(\ell\) of the preceding disproof, where the logarithmic width is \(W_0>3p^\ell\) and the available logarithmic margin is at least \(\beta_0=10^{-4}8^{-\ell}/2\), using \(\log(1+x)\ge x/2\) for \(0\le x\le1\). Take \(\eta_j=1/(j+2)^2\) and \(\beta_{j+1}=r\beta_j(1-\eta_j)\). The product of the factors \(1-1/(j+2)^2\) is \(1/2\) in the limit, so \(\tfrac12\beta_0 r^j\le\beta_j\le\beta_0 r^j\). For the new logarithmic widths we have
\[
 W_j/p^j=W_0-\sum_{k<j}r^k\log\left(\frac{4e^6 J_0}{\beta_k\eta_k}\right).
\]
The full infinite sum is \(O(1+\log(1/\beta_0))=O(1+\ell)\) with constants independent of \(\ell\): the other contributions grow only linearly or logarithmically in \(k\) and are weighted geometrically. Fix \(\ell\) so large that \(W_j/p^j>1\) for every \(j\). The new lower endpoints satisfy \(L_{j+1}\ge L_j^p\) upon choosing \(J_0\ge2\); thus every band contains an integer and \(\log\lceil L_j\rceil\ge p^j\log L_0\). At \(n_j=\lceil L_j\rceil\), we obtain \(|e(n_j)|\log n_j\ge \tfrac12\beta_0\log L_0>0\), alternating in sign. Finally \(a(n)/M(n)-1=\exp(e(n))-1\sim e(n)\) when \(e(n)\ne0\) tends to zero. This concludes both assertions.
