"""Integer checks independent of the rounded long sweep."""
from fractions import Fraction as F
M=6852224
E=(2,4,22,1130)
a=[]
for n in range(10002):
    b=6 if n==0 else 1 if n==1 else -1 if n in E else 0
    if n:b+=5*a[-1]
    if n>=2:b+=a[-2]
    for e in E:
        if n>e:b-=a[n-e-1]
    if n>=2:assert b*a[-2]<=a[-1]**2<(b+1)*a[-2]
    a.append(b)
assert (4*a[11]-1)*20 > 4*a[10]*103
assert F(80000*2700*2260,2**96) < F(7,10**18)
assert F(7*7,10**18)+F(4,2**96)<F(5,10**17)
assert F(1000605424862,10**12)**9999>10
# Avoid ever materialising powers with tens of millions of bits.
block=1000
exponent=683
assert 103**block>20**block*11**exponent
quot,rem=divmod(M-1,block)
# Use finer per-block exponent to keep enough significant digits.
block=10000; exponent=6835
assert 103**block>20**block*11**exponent
quot,rem=divmod(M-1,block)
assert 6*11**(exponent*quot-4679999)*103**rem > 2*1131*11*6**1130*20**rem
print('Floor prefix, residual bounds and norm cutoff verified.')
