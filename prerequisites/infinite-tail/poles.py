"""Conservative rational constants for the explicit late-pole bound."""
from fractions import Fraction as F
from math import factorial
E=(2,4,22,1130)
M=6852224
s=F(2,10**11)
d=F(2,10**5)
def exupper(x):assert 0<=x<1;return 1/(1-x)
def exlower(x,n=16):return sum(x**j/factorial(j) for j in range(n+1))
def coslower(x):return F(11,24)*x*x
assert s*(2+M+sum(E))/(1-M*s)<F(138,10**6)
assert min(coslower(F(2,100)),coslower(F(22,1130)),coslower(1130*F(16,10**6)))>F(139,10**6)
der=2*exupper(d)+sum(e*exupper(e*d) for e in E)
assert der<1190 and der/(1-1190*d)<1250
assert F(2*22*18,7*M)+F(1,10**8)<d
assert 1250*d/M<F(1,10**8)
assert 74*F(4,10**14)<F(5,10**12)
assert F(2,10**8)/(M-1250)<F(2,10**14)
assert (1-(1130*d)**2/12)/2>F(499,1000)
assert sum(E)*(1-(1130*d)**2/6)-2>1155
assert 2*F(499,1000)*1130**2+1155**2>2600000
assert F(1300000,1)/(1+2600000*d*d)>1290000
assert 2*F(31415,10000)-1250*d>F(625,100)
assert F(1290000,1)*F(625,100)**2/(M*M*(M+1250))>F(15,10**14)
small=F(3,10**5)
assert d*exupper(d)<small
ratio=F(M+1156,M-1250)*((1+small/4)**2+small*49/32)
assert ratio<F(1002,1000)
assert 6+exupper(s)+5*exupper(M*s)<13
N=55*10**11
assert (exlower(F(825,1000))**100)>13*10**31  # N*1.5e-11 = 82.5
x=F(825,1000)
v=1/exlower(x)
g=sum(v**(k*k) for k in (1,2,3))+v**16/(1-v**9)
assert F(2004,1000)*g<F(97,100)
delta0=F(2*16,M+1156);delta1=F(2*25,M+1156)
assert delta0*F(3,100)>F(49,10**23)
assert 2*delta1+F(49,10**23)<F(1,10**4)
assert F(10,M+1156)+delta1/4+F(7,10**23)<F(1,10**4)
print('All explicit root, residue and Gaussian tail constants passed at n =',N)
