# Counting vertices by chord length

In [Scott R. Shannon’s chord-diameter construction](https://oeis.org/A358746), a regular **105-gon has 19,097,295 distinct vertices** and a regular **315-gon has 1,575,918,540**. Here a vertex is any intersection of two distinct circles, including the vertices of the regular polygon. These two counts use the [three-prime simplicity theorem](smooth-357.md). The OEIS b-file records orders through 42. Below is a pair-count formula which applies at every odd order proved simple and gives an upper bound at every odd order.

Let $n\ge3$ be odd, $m=(n-1)/2$, and $1\le d\le e\le m$. Normalize the circumradius to one. The $n$ chords of a given length class $d$ join vertex $u$ to vertex $u+d$ modulo $n$. Their circles have radius $s_d=\sin(\pi d/n)$ and centers at radius $c_d=\cos(\pi d/n)$, with arguments $(2u+d)\pi/n$. Fix one chord of class $d$ and consider all of class $e$. Their smaller center-angle separations are $h\pi/n$ for $0\le h\le n$, $h\equiv e-d\pmod 2$. Each interior $h$ occurs twice, and either end occurs once if present. For $d=e$, omit $h=0$ to exclude the identical circle.

Write $H_{de}$ for that set of $h$ and $w_h=2-\mathbf1_{h=0}-\mathbf1_{h=n}$. Put
$$
 x_h=c_d^2+c_e^2-2c_dc_e\cos(\pi h/n),\quad L=(s_d-s_e)^2,\quad U=(s_d+s_e)^2.
$$
At separation $h$ there are exactly
$$
 I_{de}(h)=\mathbf1_{x_h\ge L}+\mathbf1_{x_h>L}-\mathbf1_{x_h\ge U}-\mathbf1_{x_h>U}
$$
circle intersection points. In particular tangencies count once, whether internal or external. The centers of distinct diameter circles are distinct here: their central distances strictly distinguish their length classes, and within a class their midpoint angles are distinct. The number of incidences of an intersection point with an unordered pair of circles is
$$
 P(n)=\sum_{1\le d\le e\le m}\frac{n}{1+\mathbf1_{d=e}}
       \sum_{h\in H_{de}} w_h I_{de}(h).
$$
For $d<e$ fixing the first chord and multiplying by $n$ counts each pair once. For $d=e$ this counts each pair twice. All $x_h$ increase strictly with $h$, so four binary searches suffice per length pair.

Every original polygon vertex lies on precisely $n-1$ diameter circles. Indeed the circumcircle and each diameter circle are distinct at odd order and already intersect at the two chord endpoints. Thus each original vertex contributes $\binom{n-1}{2}$ to $P(n)$. An off-vertex point on $r\ge2$ circles contributes $\binom r2$. It follows that
$$
 A358746(n)\le P(n)-n\left(\binom{n-1}{2}-1\right),
$$
with equality exactly when off-vertex simplicity holds. This yields the claimed formula on the proved families without needing to construct or numerically identify any intersection points.

| $n$ | Pair incidences $P(n)$ | Tangent pairs | Distinct vertices |
|---:|---:|---:|---:|
| 105 | 19,659,570 | 0 | 19,097,295 |
| 315 | 1,591,397,640 | 0 | 1,575,918,540 |

The [exact sign calculation](shannon_count.py) uses $C_j=2\cos(\pi j/n)$. For $\varepsilon\in\{-1,1\}$,
$$
4\bigl(x_h-(s_d+\varepsilon s_e)^2\bigr)
=2C_{2d}+2C_{2e}-C_{h+d+e}-C_{h-d-e}-C_{h+d-e}-C_{h-d+e}
-2\varepsilon C_{d-e}+2\varepsilon C_{d+e}.
$$
It bounds these expressions with integer intervals derived from Arb. If an interval includes zero, exact divisibility by $\Phi_{2n}$ detects equality, since $C_j=X^j+X^{-j}$ at $X=e^{\pi i/n}$. A remaining nonzero sign is determined by increasing interval precision. Run `python3 shannon_count.py 105 315` with python-flint and assertions enabled. The same calculation reproduces all 20 odd-order values 3 through 41 in [Shannon’s published table](https://oeis.org/A358746/b358746.txt).
