# A cubic exclusion for simultaneous square XORs

Alex Ratushnyak's [A224242](https://oeis.org/A224242) asks whether infinitely many nonnegative integers $k$ outside [A059153](https://oeis.org/A059153) make both
$$
D_+(k)=k^2\mathbin{\mathrm{XOR}}(k+1)^2,\qquad
D_-(k)=k^2\mathbin{\mathrm{XOR}}(k-1)^2
$$
squares. A059153 consists of $k=t(t-2)/2$ with $t=4,8,16,\ldots$.

**Theorem.** Every positive simultaneous solution is divisible by four. If $t=2^{v_2(k)}\ge16$, then
$$
k=t(t-2)/2\quad\hbox{or}\quad k\ge t^3/8.
$$
Thus for bounded $k/t^2$, all simultaneous solutions with sufficiently large $v_2(k)$ belong to the family recorded by Ratushnyak. The question of infinitely many exceptions remains open.

For the first assertion, if $k=2\bmod 4$, either XOR is 5 modulo 8. If $k$ is odd, the neighbor equal to 2 modulo 4 makes its corresponding XOR 5 modulo 8.

Let $t\ge16$ and $0<k<t^3/8$. For $x=k,-k$, put $D=x^2\mathbin{\mathrm{XOR}}(x+1)^2$. Write AND for bitwise intersection. Since $x^2\mathbin{\mathrm{XOR}}D=(x+1)^2=x^2+D-2(x^2\mathbin{\mathrm{AND}}D)$, we have
$$
D\equiv 1+2x\pmod{2t^2}.
$$
Here $t^2\mid x^2$, so its lowest $2v_2(k)$ bits vanish. In particular, a square root $r\ge1$ of either XOR has $r^2\equiv1\bmod 2t$, hence $r\equiv\pm1\bmod t$. Indeed, of the two adjacent even numbers $r-1,r+1$, one has exactly one factor of two and the other is divisible by $t$. This includes $r=1$.

Let $B=t^3/2$, a power of two strictly exceeding $4k$. The interval from $(k-1)^2$ to $(k+1)^2$ has length $4k<B$, so one adjacent pair lies in a common integer block $[jB,(j+1)B)$. Its XOR is less than $B$. Write its root $r=i t+e$ with $e\in\{-1,1\}$, $i\ge0$. Thus $i<\sqrt{t/2}+1/t$. The square of the latter bound is less than $t/2+1$ for $t\ge16$. Since $t/2$ is integral, $i^2\le t/2$.

The congruence modulo $2t^2$ gives $x/t\equiv i^2t/2+e i\bmod t$. The left side is odd, so $i$ is odd. Multiplying by the sign of $x$, we can write
$$
k=a t^2/2+b t,\qquad a\text{ odd},\quad b=\pm i.
$$
Here $a>0$ because $k>0$ and $|b|<t/2$, and $a\le 2k/t^2+2i/t<t/4+1$. Thus $a\le t/4$, $b^2+a<t$, and $2|b|<t$.

We evaluate the forward XOR in base $t$. Write $k^2=H t^3+b^2t^2$, where $H=a^2 t/4+ab$ is integral and nonnegative because $b^2t^2<t^3$ and $k^2\ge0$. If $b>0$, the forward square has the same high part $H t^3$, middle digit $b^2+a$, and low two digits of value $2bt+1$. If $b<0$, its middle digit is $b^2+a-1$ and the low two digits have value $t^2+2bt+1$. The established inequalities ensure that these are canonical blocks. Since $t$ is a power of two, ordinary binary XOR acts independently on each block. Consequently
$$
D_+(k)=Ct^2+2bt+1,\quad
C=\begin{cases}
b^2\mathbin{\mathrm{XOR}}(b^2+a),&b>0,\\
1+[b^2\mathbin{\mathrm{XOR}}(b^2+a-1)],&b<0.
\end{cases}
$$
Both operands have the same high part, so $D_+<t^3$. Write its square root $jt+f$ with $f=\pm1$, $j\ge0$, as above. We have $j\le\sqrt t+1/t$ and $j+|b|\le\sqrt t+1/t+\sqrt{t/2}<t/2$ for $t\ge16$. Reduction modulo $t^2$ gives $fj\equiv b\bmod t/2$. Therefore $fj=b$, and comparison of the square coefficients gives $C=b^2$.

For $b>0$, cancelling the XOR forces $b^2+a=0$, impossible. For $b<0$ it gives $b^2+a-1=b^2\mathbin{\mathrm{XOR}}(b^2-1)=1$, since $b$ is odd. Hence $b=-1,a=1$, as claimed.

For completeness the source family does give simultaneous hits. When $k=t(t-2)/2$, the forward difference $2k+1=(t-1)^2<t^2$ touches none of the occupied bits of $k^2$. The backward square equals $(k^2/t^2-1)t^2+2t+1$. The quotient $k^2/t^2=(t/2-1)^2$ is odd, so XOR with its predecessor gives 1, and $2t+1<t^2$. Thus the two XORs are $(t-1)^2,(t+1)^2$, including $t=4$.

The one-sided inverse for consecutive square XORs was proved in [Squee451, 29 November 2026](https://github.com/lefttosolve2/open-math-agents/pull/61561). The earlier [AlphaProof Nexus existence proof](https://github.com/google-deepmind/alphaproof-nexus-results/blob/main/APNOutputs/OEIS/A224515_conjecture_existence.lean) concerns odd square targets. The simultaneous high-divisibility exclusion uses both neighboring squares.
