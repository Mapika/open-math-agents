"""Independent comparison of the literal strict orbit and cubic coefficient series."""
from fractions import Fraction

def compare(a,b):
    m=Fraction(b,a)
    u=[a,a*b]; c=[]
    for i in range(80):
        n=(a if i==0 else -1 if i==2 else 0)
        n+=b*c[-1] if i>=1 else 0
        n-=m*c[-3] if i>=3 else 0
        c.append(n)
        if i>=2:
            if u[-2]<=0: return 'stopped'
            u.append((u[-1]**2-1)//u[-2])
        if u[i]!=c[i]: return i
    return 'matches'
for a in range(1,26):
    for b in range(1,51):
        r=compare(a,b)
        assert (r=='matches')==(a>=2 and b%a==0),(a,b,r)
        if a==1 and b>=2: assert r==4
        if b%a and b>=2: assert r==5
print('1,250 parameter pairs compared through term 79, first disagreement or termination.')
