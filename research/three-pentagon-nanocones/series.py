"""Hilbert series of oriented, marked, three-pentagon fillings, by side parameter n."""
import itertools
from collections import Counter
from functools import reduce
from operator import mul
import PyNormaliz as normaliz
import sympy as sp

class V(tuple):
    def __add__(self,z):
        if isinstance(z,int):z=vec(z)
        return V(a+b for a,b in zip(self,z))
    __radd__=__add__
    def __neg__(self):return V(-a for a in self)
    def __sub__(self,z):return self+-z
    def __rsub__(self,z):return z+-self
def vec(x=0):return V([0]*5+[x])
n,h,x,j,y=[V(int(i==k) for i in range(6)) for k in range(5)]
def eq(v):return [v,-v]

def branches(e):
    # 3-side first fixed-side strip and then first defect.
    s,t = n+h,n+e-h
    for end in (False,True):
        I=[n-1,h,t-1,x]
        if end:
            I+=eq(x-s)
            Q=[vec(),t-1,t-1,s]
        else:
            I+=[s-1-x]
            Q=[s-1-x,t,t-1,x+1]
        # deterministic rotation to a positive pair of opposite sides
        for kind in range(3):
            a,b,c,d=Q
            if kind==0: J=I+[a-1,c-1,b,d]
            elif kind==1: J=I+eq(a)+[b-1,d-1,c]; a,b,c,d=b,c,d,a
            else: J=I+[a-1,b-1,d-1]+eq(c); a,b,c,d=b,c,d,a
            J=J+[j,y]
            for left,right in itertools.product((0,1),repeat=2):
                K=J+([j-b] if left else [b-j-1])+([j-d] if right else [d-j-1])
                excess=(j-b if left else vec())+(j-d if right else vec())
                a1=a+j-excess;b1=vec() if left else b-j;c1=c-excess;d1=vec() if right else d-j
                K=K+[a1-1,c1-1]
                # y strictly below final endpoint; an initial corner at d=0 can only be the linear chain.
                if right:
                    before=K+[y-1,a1-1-y]
                    z=[a1-1-y,b1,c1-1,vec(),y]
                else:
                    before=K+[a1-1-y]
                    z=[a1-1-y,b1,c1,d1-1,1+y]
                yield before+z+[z[(i+2)%5]+z[(i+3)%5]-z[i] for i in range(5)]
                if not left:
                    endK=K+eq(y-a1)
                    z=[vec(),b1-1,c1-(1 if right else 0),vec() if right else d1-1,a1-(1 if right else 0)]
                    yield endK+z+[z[(i+2)%5]+z[(i+3)%5]-z[i] for i in range(5)]
                elif right:
                    yield K+eq(y)+eq(a1-c1)
def series(e):
    total=Counter()
    for ineqs in branches(e):
        if any(all(a==0 for a in v[:5]) and v[-1]<0 for v in ineqs):continue
        rows=[list(v) for v in sorted(set(ineqs)) if any(v)]
        P=normaliz.Cone(inhom_inequalities=rows, grading=[[1,0,0,0,0]])
        coeff,dens,offset=P.HilbertSeries()
        for i,c in enumerate(coeff):
            if c:total[i+offset,tuple(dens)]+=c
    X=sp.Symbol('t')
    return sp.factor((1-X)*sum(c*X**i/reduce(mul,(1-X**d for d in ds),1) for (i,ds),c in total.items()))
if __name__=='__main__':
    for e in (0,1):print(e,series(e),flush=True)
