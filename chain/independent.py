"""Upper floor bound using interval trigonometry on 32,768 sectors."""
from flint import arb as R, ctx
from math import ceil

ctx.prec = 100
M = 6852224
E = (2, 4, 22, 1130)
P = 32768
b = 1 + R(1)/10**6
gamma = R('5.15').union(R('5.17'))
r = R(1).union(b)
cr = gamma*r
pi = R.pi()
slack = pi/P + pi/(2*M)
one = R(1)
first = R(0)
second = R(0)
for i in range(P//2 + 1):
    center = 2*pi*i/P
    theta = center + R(0, slack)
    co = theta.cos()
    real = 5 + (r-1/r)*co - sum(r**e*(e*theta).cos() for e in E)
    blo = one.max(real.lower())
    a = (1 + cr**2 - 2*cr*co).upper()
    b1 = (1 + r**2 + 2*r*co).upper().sqrt()
    multiplier = 1 if i in (0, P//2) else 2
    first += multiplier*a.sqrt()*b1/blo**3
    second += multiplier*a*b1/blo**3
count = ceil(M/P)+1
first *= R(count)/(M-1200)
second *= R(count)/(M-1200)
print("First centered difference absolute bound", first)
print("Second centered difference absolute bound", second)
print("Upper floor defect", second + first**2)
assert second+first**2 < 1

# Literal floors versus coefficients, including both sides of the short correction.
coeff = []
orbit = [6,31]
A = {0:6, 1:1, **{e:-1 for e in (*E, M)}}
D = {1:-5, 2:-1, **{e+1:1 for e in (*E, M)}}
for n in range(2501):
    coeff.append(A.get(n,0)-sum(v*coeff[n-j] for j,v in D.items() if j<=n))
    if n>=2:
        orbit.append(orbit[-1]**2//orbit[-2])
    assert orbit[n]==coeff[n]
print("Exact floor agreement through", n, "initial orbit", orbit[:10])
for n in (10*M-2, 4799999999):
    print("R85 endpoint", n, "maps to k,s", 1+(n+4)//M,(n+4)%M)
for n in (4800000000,13700000000,69000000000):
    print("R84 endpoint", n, "maps to k", (n+4+M)//(M+1156))
