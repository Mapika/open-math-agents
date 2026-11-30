"""Directed rational checks for both error estimates and the order corollary."""
from fractions import Fraction as F
M=6852224
N=10*M-2
K=80000
r=F(1000605424862,10**12)
S=2**448
T=2**110
b=F(1,5)
# Finite coefficient residuals versus an exact Laurent/casual coefficient.
step=F(64*T,S)+2*T*b**384
assert step < F(1,2**331)
ce=2700*step*sum(K**j for j in range(1,12))
assert ce < F(1,2**130)
# An output is obtained by at most nine positive backward passes.
le=(F(5,4)**9)*ce + 9*F(5,4)**9*F(3*T,S) + 3*K**11*2**9*F(2,5)**384*F(5,3)
assert le<F(1,2**120)
# The past and full/short-pole replacements on r and the future on 0.9.
assert r**2000>2 and r**1000<2
assert 11*150*11000**11*F(1,2**(M//2000)) < F(1,2**200)
assert M//1000+1<7000
assert 300*11000**11*2**7000*F(1,5**10000) < F(1,2**200)
assert r*F(9,10)<F(91,100) and F(91,100)**1000<F(1,2**100)
assert 3000*F(1,2**(100*(M//1000))) < F(1,2**200)
assert F(1,6**8*2**91)>F(3,2**200)
# Logarithms avoided by comparisons in 10,000th powers.
assert F(515,100)**10000 > 12**6595
assert F(517,100)**10000 < 12**6612
lo=N//10000*6595
hi=((M+9999)//10000)*6612
assert 6*12**(lo-hi-40599999)>12*(M+1)
print("All error and norm bounds passed; order threshold 40,600,000.")
