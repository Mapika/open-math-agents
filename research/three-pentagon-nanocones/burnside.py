"""Exact generating functions for the reflection-fixed classes and Burnside average."""
import sympy as sp
from series import n,h,x,j,y,V,vec,eq,series
import PyNormaliz as nm
from functools import reduce
from operator import mul
X=sp.Symbol('t')
def reflect_series(e):
    I=[n-1,h,n+e-h-1]
    s,t=n+h,n+e-h
    # Five variables (n,h,x,j,y); unused variables are fixed at zero.
    base=I+eq(j)
    # single central pentagon, two fillings for each 1<=y<=min(x,t-1).
    one=base+eq(s-x-x)+[y-1,x-y,t-1-y]
    # reflected pair, y,s-y
    z=[y,s-y-y-1,y,t-1,t-1]
    two=base+eq(x)+z+[z[(i+2)%5]+z[(i+3)%5]-z[i] for i in range(5)]
    # three pentagons, t<=x=half the side
    three=base+eq(s-x-x)+eq(y)+[x-t]
    G=0
    for w,ineq in [(2,one),(1,two),(1,three)]:
        P=nm.Cone(inhom_inequalities=[list(v) for v in sorted(set(ineq)) if any(v)],grading=[[1,0,0,0,0]])
        cs,ds,offset=P.HilbertSeries()
        G+=w*sum(c*X**(i+offset) for i,c in enumerate(cs))/reduce(mul,(1-X**k for k in ds),1)
    return sp.factor((1-X)*G)
if __name__=='__main__':
    for e in (0,1):
        M=series(e);R=reflect_series(e)
        G=sp.factor((M+3*R+2*X/(1-X)**2)/6 if e==0 else (M+R)/2)
        E=[X*(X**7+X**5+X**4+2*X**3+2*X+1),X*(3*X**5+2*X**4+5*X**3+6*X**2+6*X+2)][e]/((1-X)**4*(1+X)**2*(X**2+X+1))
        assert sp.cancel(G-E)==0
        print('e=',e,'identity=',M,'reflection=',R,'unmarked=',G)
