"""Upper bound the full centered second difference through an angular residue sum."""
from fractions import Fraction as F
from math import ceil, isqrt
from residues import R, M, P, scale, E, cos
total=0
for j in range(P):
    lo=max(F(1),5-sum(F(cos[(j*e)%P],scale) for e in E)-F(1,4))
    # cos for actual z differs from cos of the sector center by < 1/1000.
    cmax=min(F(1),F(cos[j],scale)+F(1,1000))
    cmin=max(F(-1),-F(cos[(j+P//2)%P],scale)-F(1,1000))
    t=F(517,100)*R
    square=1+t*t-2*min(5*cmin,t*cmin)
    other=1+R*R+2*max(cmax,R*cmax)
    upper=F(isqrt(ceil(other*scale**2))+1,scale)
    total+=ceil(10**8*square*upper/lo**3)
bound=F((ceil(F(M,P))+1)*total,(M-1200)*10**8)
assert bound<F(3,4)
print('Centered second difference uniformly below',ceil(100000*bound)/100000)
