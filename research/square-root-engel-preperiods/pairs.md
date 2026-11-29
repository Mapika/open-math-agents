# A prime obstruction for distinguished Engel words

Retain the assumptions of the [integer terminal-word restrictions](distinguished.md). For even word length put $M=m$ and take the interior digits $a_i=w_{2+i}$ through $w_{n-2}$. For odd length put $M=s$ and use $a_i=w_{1+i}$ through $w_{n-2}$. There are always an odd number $2j+1$ of interior digits. For a prime $p$ consider these two conditions:

1. $p$ divides every even-indexed $a_{2i}$, including $a_0$.
2. $v_p(a_{2i-1})\le v_p(a_{2i})$ for $1\le i\le j$.

Then $p^{\sum_{i=0}^j v_p(a_{2i})}$ divides a single positive integer $h<M$. The same $h$ works for all qualifying primes. Consequently the product of all these prime powers is strictly less than $M$. This rules out distinguished integer radicands, at every length under consideration, whenever the interior digits form a divisibility chain. More generally it suffices for $a_0$ to divide every even-indexed interior digit and for each odd-indexed digit to divide its successor. These conditions impose no relation between an even digit and the next odd digit.

For the proof put $V_{-1}=V_0=1$ and $V_{i+1}=V_i+V_{i-1}/a_i$. The [signed norm identities](distinguished.md) give $V_{2j+1}=M/h$ with $h$ a positive integer, and $V_{2j+1}>1$. For the prime under consideration let $D_i=\prod_{t=0}^i a_{2t}$, $O_i=D_iV_{2i+1}$, $E_i=D_iV_{2i}$. Initially $O_0=a_0+1$ and $E_0=a_0$. With $x=a_{2i+1}$ and $y=a_{2i+2}$, two recurrence steps give
$$E_{i+1}=y O_i+(y/x) E_i,\qquad O_{i+1}=E_{i+1}+O_i.$$
In the localized rationals with denominator prime to $p$, the factor $y/x$ is integral, and $y\equiv0\pmod p$. Inductively $E_i\equiv0$ and $O_i\equiv1\pmod p$. Thus $v_p(V_{2j+1})=-v_p(D_j)$, giving the claim from $V_{2j+1}=M/h$. In the stated special families every prime dividing $a_0$ qualifies, so $a_0\mid h$. Since $h<M\le m\le a_0$, this is impossible, including $a_0=1$. Here $s\le m$ follows from $s^2\le k<(m+1)^2$. The obstruction is a restriction on the distinguished branch only. General words and the other terminal divisors remain open.
