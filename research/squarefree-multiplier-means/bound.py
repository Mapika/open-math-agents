"""Upper bound for the limiting mean, using independent prime-square residues."""
from math import isqrt
J=8
P=50_000
D=10**28
is_prime=bytearray([1])*(P+1)
is_prime[:2]=bytes(2)
for p in range(2,isqrt(P)+1):
    if is_prime[p]:
        is_prime[p*p::p]=bytes((P-p*p)//p+1)
prob=[D]+[0]*((1<<J)-1)
for p in range(2,P+1):
    if not is_prime[p]:continue
    m=p*p
    classes={}
    for k in range(1,J+1):
        if k%p:
            a=pow(k,-1,m)
            classes[a]=classes.get(a,0)|(1<<(k-1))
    total=[x*(m-len(classes)) for x in prob]
    for hit in classes.values():
        for t,x in enumerate(prob):
            total[t|hit]+=x
    prob=[(x+m-1)//m for x in total]
def upper(j):
    prefix=(1<<j)-1
    return sum(x for t,x in enumerate(prob) if t&prefix==prefix)
# Summands P(M>j), 0<=j<=99. Beyond the first J, use monotonicity.
A=D
for j in range(1,100):
    r=min(j,J)
    A+=upper(r)+(D*r+P-1)//P
print('Upper bound sum through j=99:',A,'/',D,flush=True)
assert A*100 < 155*D
assert A*1000 < 1485*D
error=sum(prob)-D
lower=D+sum(upper(j)-error for j in range(1,J+1))
print('Lower bound sum through j=8:',lower,'/',D)
assert lower*100 > 146*D
