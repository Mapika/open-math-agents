"""Small rational inequalities used in the second block."""
from fractions import Fraction as F
import constants as c
M=6852224
r=F(1000605424862,10**12)
assert F(80000*2700*3500,2**160)*(1+(1+r)*80000)<F(1,10**29)
assert F(1,2**75)-F(1,10**29)>F(1,2**76)
assert r**3000>5
# Since M-2 exceeds 100 blocks of 3000, r^(M-2)>5^100.
assert M-2>100*3000 and 5**100>8000000*2**90
assert sum(r**e for e in c.E)+r+6<13
assert 5**20>3*(M+1)
print('Second-block error and bootstrap constants verified.')
