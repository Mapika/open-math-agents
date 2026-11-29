"""Rule out a reciprocal dominant root using exact rational interval arithmetic."""
from fractions import Fraction as Q
from math import ceil, floor
from blocks import endpoints, initial_terms

def interval(x):
    return (x,x)
def add(x,y):
    return x[0]+y[0],x[1]+y[1]
def times(x,y):
    p=[a*b for a in x for b in y]
    return min(p),max(p)
def reciprocal(x):
    assert x[0]*x[1]>0
    return 1/x[1],1/x[0]
def bound(shift):
    _,u,v=endpoints(shift,140)
    L=Q(v+1,u+1),Q(v+2,u)
    assert Q(27,10)<L[0] and L[1]<3
    L2=times(L,L)
    a={i:Q(x+shift)+Q(1,2) for i,x in enumerate(initial_terms(shift,18),1)}
    assert a[16]>1001
    def offset(n):
        return add(interval(a[n+2]),times(interval(-2*a[n+1]),L))
    def delta(n):
        return add(offset(n),times(interval(a[n]),L2))
    def intersect(n,power,old):
        low,high=delta(n)
        new=times((low-1,high),power)
        return (max(new[0],old[0]),min(new[1],old[1])) if old else new
    power=interval(Q(1))
    Y=None
    for n in range(1,17):
        power=times(power,L)
        lo,hi=delta(n)
        assert -Q(1,4)<=lo<=hi<=Q(5,4)
        Y=intersect(n,power,Y)
    power=interval(Q(1))
    for n in (0,-1,-2):
        off=offset(n)
        target=add(times(Y,reciprocal(power)),(Q(0),Q(1)))
        poss=times(add(target,(-off[1],-off[0])),reciprocal(L2))
        lo=ceil(poss[0]-Q(1,2));hi=floor(poss[1]-Q(1,2))
        print(shift,n,'possible values of twice the centered endpoint:',[2*k+1 for k in range(lo,hi+1)])
        if hi<lo:
            return n
        assert hi==lo
        a[n]=Q(2*lo+1,2)
        Y=intersect(n,power,Y)
        power=times(power,reciprocal(L))
    raise ArithmeticError("No contradiction found")
if __name__=='__main__':
    assert [bound(c) for c in (5,6,7)]==[-2,0,0]
