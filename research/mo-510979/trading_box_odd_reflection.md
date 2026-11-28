# An obstruction to time reversal at odd trade length

Suppose a schedule on odd $n$ attains all $n^2$ incidences in exactly $T=\binom n2$ trades. Write each state as a bijection $M_i$ from tokens to boxes. Assume there are involutions $b$ of the boxes and $t$ of the tokens, independent of time, such that
$$
 M_{T-i}=bM_i t^{-1}\qquad(0\le i\le T).
$$
Then $T$ is even. In particular no such exact time reversal can give the sought schedule at an order $n\equiv3\pmod4$. [Source](https://mathoverflow.net/questions/510979) · [Positive even-length reflection](trading_box_quarter_family.md)

Each incidence occupies one integer time interval, because after leaving a box a token cannot return to it at the incidence lower bound. If a token and a box are both fixed by their respective involutions, their interval is invariant under $i\mapsto T-i$. If $T$ is odd, it therefore includes both central times. Write $f$ for the number of fixed boxes and $g$ for the number of fixed tokens. Each is positive since $n$ is odd. Every one of the $fg$ possible fixed-token/fixed-box incidences must be present in the same central configuration. Bijectivity therefore forces $f=g=1$.

Both involutions now have $(n-1)/2$ transpositions, so their signs agree. The two central configurations $M_{(T-1)/2}$ and $M_{(T+1)/2}$ then have the same sign by the reflection equation. They differ by a single transposition and have opposite signs. This contradiction proves the assertion.

The involution hypothesis can equally be omitted for $n\ge3$. Applying the state equation twice gives $b^2M_i=M_it^2$ at every time. Thus $b^2$ commutes with $M_{i+1}M_i^{-1}$, the actual box transposition at step $i$. The traded pairs form a connected graph since every token visits every box. Its edge transpositions generate the full symmetric group, whose center is trivial. Consequently $b^2$ is the identity, and then so is $t^2$.

The independent reviewer verified the interval and central-sign argument, and observed that all uniform relabelings reversing a covering schedule must be involutions by the preceding centralizer calculation. The obstruction concerns exact reversal of the full schedule. It allows two reflected outer parts with a middle block that has its own asymmetric schedule.
