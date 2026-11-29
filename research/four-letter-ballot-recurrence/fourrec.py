"""Evaluate the proven finite-descent recurrence matrix for A215562 at an integer N."""
from functools import lru_cache
from math import prod
from flint import fmpq,fmpq_poly,fmpq_mat
from terms import terms

def qval(x):return fmpq(x.numerator,x.denominator)
def matrix(N,r=8):
    x=fmpq_poly([0,1]);one=fmpq_poly([1]);zero=fmpq_poly([])
    # Falling factorial (a+slope*x) of the given length.
    @lru_cache(None)
    def ff(a,b,slope):
        if not b:return one
        return ff(a,b-1,slope)*(a-(b-1)+slope*x)
    A,B=4*r+2,2*r+1
    rows=[]
    for e in [-1,0]:
        h=fmpq(e,2)
        hi=N+r+1
        Inc=4*(hi-x)**2*(4*N+A-x)*(2*N+h+B-x)
        Dec=(2*N-x)**2*x*(x+1)
        out=[[] for k in range(4)]
        # The k-th basis element is the exact polynomial difference at Y=x^k.
        pows=[]
        for i in range(r+1):
            f=zero
            for e1,t,d,s,w,g in terms():
                if e!=e1:continue
                num=prod(4*N+j for j in range(1,4*i+1))*prod(2*N+h+j for j in range(1,2*i+t+1))
                den=prod(N+j for j in range(1,i+1))**2
                const=qval(g)*num/den
                u=ff(2*N+2*i,2*i+1,-1)*ff(2*N+2*i-w,2*i-w+1,-1)
                u*=ff(hi,r+1-i,-1)*ff(hi,r+1-i+w,-1)
                u*=ff(0,s,1)*ff(1,1-d,1)
                u*=ff(4*N+A,A-4*i-s,-1)*ff(2*N+h+B,B-2*i-t+d,-1)
                f+=const*u
            while f.degree()>=4:
                j=f.degree()-4
                while len(pows)<=j:
                    k=len(pows);pows.append(Inc*(x+1)**k-Dec*x**k)
                f-=pows[j]*(f.leading_coefficient()/3)
            for k in range(4):out[k].append(f[k])
        rows+=out
    return fmpq_mat(rows)
