from fractions import Fraction as F
from math import factorial
E=(2,4,22,1130)
M=6852224
s=F(4,10**10);d=F(9,10**5)
def exup(x):assert 0<=x<1;return 1/(1-x)
def exlo(x,n=16):return sum(x**j/factorial(j) for j in range(n+1))
def coslo(x):return F(11,24)*x*x
assert (2+M+sum(E))*s/(1-M*s)+F(1,10**8)<F(28,10000)
assert min(coslo(F(8,100)),coslo(22*F(36,10000)),coslo(1130*F(74,10**6)))>F(28,10000)
assert 1130*F(36,10000)<3*F(31415,10000)/2
der=2*exup(d)+sum(e*exup(e*d) for e in E)
assert der/(1-der*d)<1500
assert F(2*22*81,7*M)+F(1,10**7)<d
assert F(74,10**6)*M+1500*d+F(2,10**8)<82*2*F(31415,10000)
assert 1500*d/M<F(1,10**7)
assert 2*163*F(4,10**14)<F(1,10**10)
assert F(2,10**8)/(M-1500)<F(2,10**14)
assert (1-(1130*d)**2/12)/2>F(498,1000)
assert sum(E)*(1-(1130*d)**2/6)-2>1153
assert 2*F(498,1000)*1130**2+1153**2>2600000
assert F(1300000,1)/(1+2600000*d*d)>1260000
assert 2*F(31415,10000)-1500*d>F(614,100)
assert F(1260000,1)*F(614,100)**2/(M*M*(M+1500))>F(14,10**14)
small=F(1,10**4)
assert d*exup(d)<small
assert F(M+1156,M-1500)*((1+small/4)**2+small*49/32)<F(1003,1000)
assert 6+exup(s)+5*exup(M*s)<13
de=F(32,M+1156)
assert F(49*13*10**8,1)/(exlo(F(1),15)**150)/de<F(1,10**40)
for N,K,err in [(5*10**11,27,F(1,10**18)),(10**12,16,F(1,10**16))]:
 a=F(14,10**14)*N;v=1/exlo(a,16)
 assert F(2006,1000)*v**((K+1)**2)/(1-v**(2*K+3))<err
assert F(22,7)/F(7,100)<4*F(336,100)**2
assert F(2006,1000)*F(336,100)<7
assert F(50,M+1156)*8+F(49,10**23)<F(1,10**4)
assert F(10,M+1156)+F(50,M+1156)*F(7,4)+F(7,10**23)<F(1,10**4)
print('Wider contour, residues and omitted-mode bounds verified.')
