"""Independent interval audit of packet spacing, exponential edges and annular radii."""
from flint import arb as I, ctx

ctx.prec = 176
M = 6852224
D = M + 1156
E = (2, 4, 22, 1130)
grid = []
for j in range(-560, 300):
    u = I(j).union(I(j + 1)) / 2000000
    ex = [ (e*u).exp() for e in E ]
    ch = u.cosh()
    sh = u.sinh()
    b = 5 + 2*sh - sum(ex)
    mu = (sum(e*v for e, v in zip(E, ex)) - 2*ch) / b
    variance = mu**2 + (sum(e**2*v for e, v in zip(E, ex)) - 2*sh) / b
    grid.append((u,mu,variance))

# Exact range for all nearest packet centers, including possible nearest ties.
kl = (2*(69000000000+M+4) + D) // (2*D)
kh = (2*(500000000000+M+4) + D) // (2*D)
assert kl > 10010 and kh < 73100
lowest = I(1000000)
for lo in range(kl,kh+1,125):
    hi = min(kh,lo+124)
    for near,far in [(I(351)/1000,I(65)/100),(I(501)/1000,I(13)/10)]:
        width = near*M/lo
        admissible = [v for u, mu, v in grid if not (mu > 1156+width or mu < 1156-width)]
        v0 = min(v.lower() for v in admissible)
        best = I(-1000000)
        for step in (10,12,14,15):
            tilt = I(step)/10
            vmax = max(v.upper() for u,mu,v in grid if not (u > tilt/lo or u < -tilt/lo))
            gain = (far*M*tilt - vmax*tilt**2*(1+I(2)/lo)/2 - (near*M)**2/(2*v0))/hi
            best = max(best,gain.lower())
        assert best > 30
        lowest = min(lowest,best)

# Independent lower bound on the positive packet used against short quotient.
scale = (I(2)/5)*31/(2*I.pi()*kh*4700000).sqrt()
assert scale.log() - (I(501)/1000*M)**2/(2*kl*1160000)>-600
circle=I(1000605424862)/10**12
assert (I(10)**7).log()-69000000000*circle.log() < -1000
assert circle > (I(15)/100000).exp()
assert 12*(-I(M)/kh).exp()<I(1)/2
assert (-I(M)/kh).exp()/I('.81')<I(1)/2
print('nearest indices:',kl,kh,'smallest certified exterior log gap:',lowest)
