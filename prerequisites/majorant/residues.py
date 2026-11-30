"""Upper bound the total modulus of the non-dominant residues by angular sectors."""
from fractions import Fraction as F
from math import ceil, factorial
P=16384
M=6852224
E=(2,4,22,1130)
R=1+F(1,10**6)
scale=4096
def upper_cos(k):
    x=F(628*min(k,P-k),100*P)
    return ceil(scale*sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(7)))
cos=[upper_cos(k) for k in range(P)]
err=R-1/R+sum(R**e-1+e*F(22,7)*(F(1,P)+F(1,2*M)) for e in E)
assert err<F(1,4)
assert 5-sum(R**e for e in E)-(R-1/R)>F(99,100)
assert R+1+sum(e*R**e for e in E)<1170
assert (1+6*R)*(1+R)<15
assert (1+F(1,10**6))**100000>F(11,10)
assert F(11,10)**60>12
total=0
for j in range(P):
    lo=max(scale,5*scale-sum(cos[(j*e)%P] for e in E)-scale//4)
    total+=ceil(F(scale**3*10**8,lo**3))
bound=F(15*(ceil(F(M,P))+1)*total,(M-1200)*10**8)
assert bound<F(1,2)
print('Uniform residue bound <',ceil(bound*100000)/100000)
