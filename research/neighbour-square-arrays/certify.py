from cluster import addpoly, solve
from math import comb
from small import small
import sys

# The three samples give degree-two translations of every type in the cluster logarithm.
seeds=[addpoly(n) for n in range(12,15)]
keys=sorted(set.union(*(set(x) for x in seeds)))
expected={5:1,6:540,7:4120,8:12188,9:31000,10:67216,11:129464}
num={5:1,6:535,7:1430,8:-3022,9:5865,10:-4405,11:1564,12:-204}
def target(n):return sum(c*comb(n-i+4,4) for i,c in num.items() if n>=i)
for n,v in expected.items():
    actual=small(n)
    print(n,actual,flush=True)
    assert actual==v==target(n)
for d in range(17 if "--extended" in sys.argv else 5):
    n=12+d
    L={k:seeds[0].get(k,0)+d*(seeds[1].get(k,0)-seeds[0].get(k,0))+comb(d,2)*(seeds[2].get(k,0)-2*seeds[1].get(k,0)+seeds[0].get(k,0)) for k in keys}
    L={k:v for k,v in L.items() if v}
    assert L==addpoly(n)
    got,states=solve(L)
    print(n,got,states,flush=True)
    assert got==target(n)
