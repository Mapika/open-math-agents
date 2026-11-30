"""Independent scaled power-series audit of Boyd's negative packet residues."""
from flint import arb, arb_poly, arb_series, ctx
from sys import argv

ctx.prec = int(argv[1]) if len(argv) > 1 else 1200
ctx.cap = 704
one = arb(1)
E = (2, 4, 22, 1130)
# Construct D directly from Boyd's short numerator.
def den(z):
    return 1 + z - z*(6 + z - sum(z**e for e in E))

def derivative(z):
    return -5 - 2*z + sum((e+1)*z**e for e in E)

p = arb('0.193')
for j in range(12):
    p = (p-den(p)/derivative(p)).mid()
w = one/(2**(ctx.prec-20))
assert den(p-w)>0 and den(p+w)<0
p = (p-w).union(p+w)
# Scale the local variable z=p*(1+t); compute H=-D(z)/t at the root.
t = arb_series([1,1]); z = p*t
D = den(z)
H = arb_series([-D[i+1] for i in range(701)])
assert H[0]>0
# Positive rescalings p^(k-3) and H(0)^(-k) can be divided out.
base = H[0]/H
minimum = arb(100); ix=None; n=0
for k in range(3,703):
    ctx.cap = k-2
    jets = (1+z)*(t**(k-3))*(base**k)
    for i,c in enumerate(jets.coeffs()):
        assert c>0,(k,i,str(c))
        if c<minimum: minimum,ix=c,(k,i)
        n+=1
    assert len(jets.coeffs())==k-2
print('all',n,'scaled jets positive; minimum',minimum.str(15),ix)
