"""Directed Arb enclosures for the Boyd annular coefficient bounds.
Run with python-flint 0.8 or later. No floating point inputs are used.
"""
from flint import arb as A, acb as C, ctx

ctx.prec = 100
E = (2, 4, 22, 1130)
M = 6852224
D = M + 1156
ulo, uhi = A('-0.00028'), A('0.00015')
sqrt2pi = (2 * A.pi()).sqrt()
cut = A('0.0005')
c = A('0.21')


def B(z, eta, j=0):
    return ((5 if j == 0 else 0) + eta * (z.exp() - (-1)**j * (-z).exp())
            - sum(e**j * (e*z).exp() for e in E))


def parameters(u):
    b = B(u, 1)
    f = B(u, 1, 1) / b
    return -f, f*f - B(u, 1, 2)/b


def cells(left, right, count):
    for i in range(count):
        yield (left+(right-left)*i/count).union(left+(right-left)*(i+1)/count)


assert parameters(ulo)[0] < 1156 - A('.65')*M/10000
assert parameters(uhi)[0] > 1156 + A('.65')*M/10000

grid = []
for u in cells(ulo, uhi, 430):
    mu, V = parameters(u)
    assert V > 1160000 and V < 4700000
    grid.append((u, mu, V))
    for eta in [1, -1]:
        b = B(u, eta)
        assert b > A('.81') and b < A('1.28')
        w = sum(e**2*(e*u).exp()*(1-(e*cut)**2/12) for e in E) - abs(u.exp()-(-u).exp())
        ell = sum(e*(e*u).exp()*(1-(e*cut)**2/6) for e in E) - (u.exp()+(-u).exp())
        assert w > 0 and ell > 0
        Z = w/b + (ell/b)**2
        assert Z/(2*V*(1+Z*cut**2)) > c
    maxangle = 3/(10000*V).sqrt()
    z = C(u,A(0,maxangle.abs_upper()))
    b = B(z,1)
    f,g,h = [B(z,1,j)/b for j in (1,2,3)]
    assert abs(h-3*f*g+2*f**3) < A('2.4')*V*V.sqrt()

# Three off-axis angle ranges. For the first range use the smaller endpoint
# deficit since its 1130-fold angle crosses pi but is still below 2*pi.
for e, angle in [(1130,A('.565')), (1130,A('5.65')), (22,A('.11')), (2,A('.14'))]:
    assert ((e*ulo).exp()*(1-angle.cos())-A('.0012'))/A('1.28') > A('.0035')
assert 2*abs(ulo.exp()-(-ulo).exp()) < A('.0012')

# U(r) bounds, U(-r*exp(it)) near pi, and derivative on positive side.
r = ulo.exp().union(uhi.exp())
q = A(5).union(A('5.17'))
p = q*r
assert (p-1)**2*(1+r)>31 and (p-1)**2*(1+r)<36
assert ((1+1/(p-1))**2*(1+r)/(1+r)) < 3  # also implied by next lines
# (1+p)/(p-1) = 1+2/(p-1), preserving dependency.
assert (1+2/(p-1))**2 < A('2.26')
assert (1+2/(p-1))**2/(1+r)<A('1.13')
assert 2*(1+1/(p-1))*(1+(1+1/(p-1))*cut)*(1+r*cut/(1+r)) + r/(1+r)*(1+(1+1/(p-1))*cut)**2 < 4
assert 4*cut < A('.003')

# Height quotient on the positive saddle side, using the secant lower bound
# for B_+(mu(u)-mu(0))/u. B_-/B_+ >= .999 for u>=0.
assert 1-4*uhi.sinh()/A('.81') > A('.999')
slope = A('.999')*(sum(e*(e+1156) for e in E)-1157*uhi.exp()-1155)
assert 4*uhi.cosh()/slope < A('0.00000154')
assert (A('.00000154')*A('.65')*M).exp()<960

# Truncated central Gaussian and errors. 2 int_3^inf exp(-v^2/2)
# <= (2/3)exp(-9/2). Tail of exp(-c v^2) uses the same Mills bound.
eps = A('2.4')*27/(6*100)
assert ((eps.exp()-1) + eps.exp()*4*3/(A(10000)*1160000).sqrt()) < A('.12')
assert A('.88')*(1-2*(-A(9)/2).exp()/(3*sqrt2pi)) > A('.87')
assert A('1.003')*(-9*c).exp()/(3*c*sqrt2pi)<A('.10')

def pi_bound(height, abs_r_minus_one, k):
    return A('1.13')*height*(abs_r_minus_one/(2*c).sqrt() +
                              r/(sqrt2pi*c*(A(k)*1160000).sqrt()))

assert uhi.exp()-1<A('.000151') and 1-ulo.exp()<A('.000281')
assert pi_bound(960,A('.000151'),10000) < A('.28')
assert pi_bound(1,A('.000281'),10000) < A('.001')
def minor_bound(height,k):
    return (A('2.26')*(1+height)*A.pi()*(A(k)*4700000).sqrt()/sqrt2pi
            * A('1.0035')**(-k))
assert minor_bound(960,10000) < A('.001')
assert A('.87')-A('.10')-A('.28')-A('.001') > A('.4')

# All tail edge saddles use |u|<=1.5/k0, |kEdge-k0|<=2.
assert (4*uhi.cosh()*A('1.5')*(1+A(2)/10010)/A('.81')).exp() < 1700
assert pi_bound(1700,A('.000281'),10000) < 1
assert minor_bound(1700,10000)<A('.001')
assert A('1.003')/(2*c).sqrt()+1+A('.001')<5

# Compare the Chernoff cost to the nearest positive saddle. Skip a cell
# only when directed interval bounds establish disjointness.
for near, far in [(A('.351'), A('.65')), (A('.501'), A('1.3'))]:
    for lo in range(10000, 73101, 100):
        hi = lo + 100
        delta = near*M/lo
        vmin = min(V.lower() for u, mu, V in grid
                   if not (mu > 1156+delta or mu < 1156-delta))
        for t in (A(1), A('1.2'), A('1.4'), A('1.5')):
            vmax = max(V.upper() for u, mu, V in grid if not (u>t/lo or u < -t/lo))
            gap = far*M*t - (1+A(2)/lo)*vmax*t*t/2 - (near*M)**2/(2*vmin)
            if gap > 30*hi:
                break
        else:
            raise AssertionError((near,lo))
assert D-A('.65')*M<A('.351')*M and A('.5')*D<A('.501')*M
assert 2*D-A('.65')*M>A('1.3')*M
assert 10010 < (69000000000+4+M)//D - 1
assert (500000000000+4+M)//D + 1 < 73100
assert 2*2*5*36*(A(4700000)/1160000*(1+A(2)/10000)).sqrt()*A(-30).exp()/(A('.4')*31)<A('.001')
print('All rigorous inequalities passed.')
