"""Independent exact calculations for the R86 critical first-failure audit."""
from collections import deque
from decimal import Decimal, getcontext, ROUND_CEILING
from fractions import Fraction as Q
from math import gcd

getcontext().prec = 50
F = [4, 1, 0, -1, -1, -1, -1, -1]
H = [0] + F
hp = sum(i*v for i,v in enumerate(H))
hpp = sum(i*(i-1)*v for i,v in enumerate(H))
p1 = Q(1,hp)
p2 = -hpp*p1*p1/(2*hp)
l1,l2 = -p1,-p2 + p1*p1/2
logK1 = 2*(Q(1,4)-1)/4+2*l1-hpp*p1/hp
assert (p1,p2,l1,l2,logK1) == (-Q(1,24),-Q(79,13824),Q(1,24),Q(91,13824),-Q(5,288))
assert (-logK1/l1,l2/l1**2) == (Q(5,12),Q(91,24))
# A second certificate for the absence of other multiple roots: resultant via Bareiss.
def det(M):
    n=len(M); sign=1; last=1
    for k in range(n-1):
        i=next((i for i in range(k,n) if M[i][k]),None)
        if i is None:return 0
        if i!=k:M[k],M[i]=M[i],M[k];sign=-sign
        p=M[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                v=M[i][j]*p-M[i][k]*M[k][j]; assert v%last==0
                M[i][j]=v//last
        last=p
    return sign*M[-1][-1]
A=H[::-1]; B=[i*H[i] for i in range(1,len(H))][::-1]
M=[[0]*i + A + [0]*(6-i) for i in range(7)] + [[0]*i+B+[0]*(7-i) for i in range(8)]
res=det(M);print('res(H,H\') =',res); assert res and gcd(res,7)==1
C=24*(Decimal(3)/2).ln(); B=Decimal(5)/12 - Decimal(91)/24*(Decimal(3)/2).ln()
print('C, B =', C,B)
# Test consecutive integer k including indices at which dropping B changes the ceiling.
for k in range(4,97):
    buf=deque(maxlen=8)
    predicted=2+int((C*k+B).to_integral_value(rounding=ROUND_CEILING))
    for i in range(predicted+4):
        cn=(F[i] if i<len(F) else 0)+k*sum(f*b for f,b in zip(F,reversed(buf)))
        if i>=2:
            h=buf[-1]**2-buf[-2]*cn
            if not (0<=h<buf[-2]):
                assert buf[-2]<=h<2*buf[-2]
                break
        buf.append(cn)
    else: raise AssertionError(k)
    print(k,i,predicted,i-predicted)
