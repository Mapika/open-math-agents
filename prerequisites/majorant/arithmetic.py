"""Small rational inequalities for the third block, stable filters, and field norm."""
from fractions import Fraction as F
M=6852224
N=20000000
r=F(1000605424862,10**12)
S=2**224
K=80000
e=F(2700*K*5*10**6,S)
et=e+(1+r)*K*(1+K)*e
print('state error',float(et))
assert et<F(1,10**40)
assert et+2*F(5125,S)+F(2*10**15,5**128)<F(1,10**38)
assert r**3000>5 and r**1000<2
assert r**20000>1025/F(26,100)
# r^s <= 2^6300; .9^1000 < 2^-140; over 550 such blocks.
assert N-2*M<6300*1000 and 3*M+1-N>550*1000 and F(9,10)**1000<F(1,2**140)
assert 10**7+2*10**10+10**15<F(5**100,2**102) and M>3000*100
assert 1000*2**(6300+102)<2**(550*140)
x=F(517,100)
assert x-5-1/x+x**-2>0
# Compare powers in blocks using integer arithmetic only.
assert F(515,100)**10000>12**6595
assert F(517,100)**10000<12**6612
lo=(N//10000)*6595
hi=((M+9999)//10000)*6612
assert lo>hi+8599999 and 6*12**(lo-hi-8599999)>12*(M+1)
print('Filter errors, Laurent contour bounds and degree 8600000 cutoff passed.')
