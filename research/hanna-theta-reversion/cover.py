"""Exact dyadic certificate for |z| < 0.49, |z+z^4| < 0.45 where z=x+x^2, |x|<=0.367, |1-2z|>=0.78."""
from fractions import Fraction as F
from collections import Counter
counts=Counter()
def prod(a,b):
    return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def add(a,b): return a[0]+b[0],a[1]+b[1]
def size(a): return a[0]**2+a[1]**2
def check(u,v,h,depth):
    # centered square of halfwidth h: |x-center|<= 3h/2
    d=3*h/2
    if size((u,v)) > (F(367,1000)+d)**2: return
    x=u,v
    z=add(x,prod(x,x))
    # For relevant points |x|<=367/1000, |x0|<=367/1000+d.
    dz=d*(1+2*F(367,1000)+d)
    w=1-2*z[0], -2*z[1]
    if 2*dz<F(78,100) and size(w)<(F(78,100)-2*dz)**2: return
    if dz<F(49,100) and size(z)<(F(49,100)-dz)**2:
        zz=prod(z,z); c=add(z,prod(zz,zz))
        # Both the center and every relevant actual z then have |z|<0.49.
        dc=dz*(1+4*F(49,100)**3)
        if dc<F(45,100) and size(c)<(F(45,100)-dc)**2:
            counts[depth]+=1;return
    assert depth<12
    for sx in [-1,1]:
        for sy in [-1,1]:
            check(u+sx*h/2,v+sy*h/2,h/2,depth+1)
check(F(0),F(0),F(3,8),0)
print(sorted(counts.items()))
