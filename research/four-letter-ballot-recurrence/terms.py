"""Weights in the two hypergeometric summands for the four-letter row."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb
# r, s, w, g for G = H J (1-x-z)(1-x-xy/z).
inventory = [(3,2,-1,-2),(3,1,0,1),(3,0,0,-1),(2,2,0,4),(2,2,-1,-4),
             (2,1,1,-2),(2,1,0,9),(2,0,0,3),(1,2,0,-4),(1,2,-1,-2),
             (1,1,1,-4),(1,1,0,-9),(1,0,0,-3),(0,1,1,-2),(0,1,0,-1),(0,0,0,1)]
def terms():
    out = defaultdict(Q)
    for r,s,w,g in inventory:
        h=w+2*r-2
        d=max(0,h)-r
        for j in range(abs(h)+1):
            e=-1 if j%2==0 else 0 # twice the base half-integer
            t=(j-1-e)//2
            sig=(-1)**(h-j) if h>=0 else 1
            out[e,t,d,s,w]+=g*Q(4)**d*comb(abs(h),j)*sig/Q(2)**abs(h)
    return [(e,t,d,s,w,g) for (e,t,d,s,w),g in sorted(out.items()) if g]
def straight(N):
    result=Q(0)
    for e,t,d,s,w,g in terms():
        for q in range(N+1):
            if q<s or q+d<0 or N-q<w:continue
            r=Q(1)
            for i in range(q+d):
                r *= (2*N+Q(e,2)+t-i)/(i+1)
            result+=g*4**q*comb(2*N-q,N)*comb(2*N-q-w,N)*comb(4*N,q-s)*r
    return result
if __name__=='__main__':
    tt=terms()
    print(len(tt),min(x[2] for x in tt),max(x[2] for x in tt),max(x[1]-x[2] for x in tt),max(x[3] for x in tt))
    for i in range(8): print(i,straight(i))
