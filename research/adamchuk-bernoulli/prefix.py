"""First-order irregular pairs suffice above the covered smooth primes until the indicated bound."""
import tarfile,sys
from fractions import Fraction
from math import comb
limit = 350000000
bound = 4881054831
covers = 39*2**22
gaps = [(63917461,64984559),(153567569,153660851)]
minimum = None
checked = 0
with tarfile.open(sys.argv[1],"r|bz2") as f:
    for item in f:
        if not item.name.endswith("/indices.txt"): continue
        for line in f.extractfile(item):
            a=list(map(int,line.split()))
            p=a[0]
            if p>limit:break
            if p<=covers and not any(x<=p<=y for x,y in gaps):continue
            checked+=1
            for l in a[1:]:
                candidate=(p*(l//2),p,l)
                if minimum is None or candidate < minimum: minimum=candidate
        break
print("additional primes checked",checked,"minimum irregular-index product",minimum)
assert minimum[0]>bound
B=[Fraction(1)]
for j in range(1,2*(bound//(limit+1))+1):
    B.append(-sum(comb(j+1,i)*b for i,b in enumerate(B))/(j+1))
    if j%2==0:
        assert abs((B[-1]/j).numerator)<limit
print("prime threshold",limit,"even Bernoulli indices checked through",len(B)-1,"prefix",bound)
