"""Exact signs for all a>=4, and exact interval exclusion for a=3."""
from fractions import Fraction
from flint import fmpz_poly

def polynomial(v):
    return v if isinstance(v, fmpz_poly) else fmpz_poly([v])

class RationalFunction:
    def __init__(self, p, q=1):
        p,q=polynomial(p),polynomial(q)
        g=p.gcd(q)
        self.p,self.q=p//g,q//g
        if self.q.leading_coefficient()<0:self.p,self.q=-self.p,-self.q
        assert self.q!=0
    @staticmethod
    def lift(x):return x if isinstance(x,RationalFunction) else RationalFunction(x)
    def __add__(self,x):
        x=self.lift(x);return RationalFunction(self.p*x.q+self.q*x.p,self.q*x.q)
    __radd__=__add__
    def __neg__(self):return RationalFunction(-self.p,self.q)
    def __sub__(self,x):return self+-self.lift(x)
    def __rsub__(self,x):return self.lift(x)+(-self)
    def __mul__(self,x):
        x=self.lift(x);return RationalFunction(self.p*x.p,self.q*x.q)
    __rmul__=__mul__
    def __truediv__(self,x):
        x=self.lift(x);return RationalFunction(self.p*x.q,self.q*x.p)
    def __rtruediv__(self,x):return self.lift(x)/self
    def __pow__(self,n):return RationalFunction(self.p**n,self.q**n)
    def check(self,strict=True):
        assert self.q[0]>0 and all(t>=0 for t in self.q.coeffs())
        assert (self.p[0]>0 if strict else self.p[0]>=0) and all(t>=0 for t in self.p.coeffs()),self.p

def bounds(a,u,n):
    R=u[1]/a
    lo=u[n+1]/u[n]
    hi=lo+1/(u[n]*(R-1))
    H=1/(lo-1)**2
    G=1/((R-1)*(lo-1))
    lm=(u[n]-G)/hi**n
    lp=u[n]/lo**n
    return lo,hi,H,lm,lp

def uniform():
    P=RationalFunction
    a=P(fmpz_poly([4,1]))
    # Coefficients through degree 8 of Boyd's quartic candidate.
    num=[a,-1,1-a,1]
    u=[]
    for n in range(9):
        val=P.lift(num[n]) if n<len(num) else P(0)
        if n>=1:val+=a*u[n-1]
        if n>=3:val-=(a-1)*u[n-3]
        if n>=4:val+=u[n-4]
        u.append(val)
    assert (u[1]-(a*a-1)).p==0
    for n in range(7):
        u[n].check()
        det=u[n]*u[n+2]-u[n+1]**2
        det.check();(u[n]-det).check(strict=False)
    lo,hi,H,lm,lp=bounds(a,u,7)
    lm.check();(lo-1).check()
    forced=[a,1,0,-1,-a]
    for j,b in enumerate(forced):
        blo,bhi=(lo*b,hi*b) if j<=2 else (hi*b,lo*b)
        low=blo-lp*(hi-1/hi)/lo**j-hi*H
        high=bhi-lm*(lo-1/lo)/hi**j+H
        if j<4:
            (low-forced[j+1]+1).check()
            (forced[j+1]+1-high).check()
        else:
            (low+a*a).check()
            (1-a*a-high).check()
    print('Exact translated polynomial tests passed for all a>=4.')

def single():
    u=[3,8]
    for _ in range(100):u.append(1+u[-1]**2//u[-2])
    a=Fraction(3);u=list(map(Fraction,u))
    lo,hi,H,lm,lp=bounds(a,u,90)
    history=[]
    for j in range(1,7):
        b=history[-1] if history else a
        prod=[b*lo,b*hi]
        bot=min(prod)-lp*(hi-1/hi)/lo**(j-1)-1/(lo-1)-1/lo**2
        top=max(prod)-lm*(lo-1/lo)/hi**(j-1)+1/lo**2
        lnum=-((-bot.numerator)//bot.denominator)
        hnum=top.numerator//top.denominator
        if j==6:
            assert lnum>hnum
            print('a=3 backward terms',history,'then empty at index',-j)
            break
        assert lnum==hnum,(j,lnum,hnum)
        history.append(lnum)

if __name__=='__main__':uniform();single()
