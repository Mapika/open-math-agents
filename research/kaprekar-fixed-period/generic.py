"""Exact chamber exhaustion for full-dimensional periodic decimal histograms.

All forms are homogeneous in (a1,a2,a3,a4,z). Conditions are strict.
A nonempty rational strict cone contains integer points after scaling.
"""
from functools import cache
import json
import islpy as isl

def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
zero=(0,)*5
basis=[tuple(int(i==j) for j in range(5)) for i in range(5)]
z=basis[4]
space=isl.Space.create_from_names(isl.DEFAULT_CONTEXT,set=['a','b','c','d','z'])
start=isl.BasicSet.universe(space)
@cache
def inequality(f):
    c=isl.Constraint.inequality_alloc(isl.LocalSpace.from_space(space)).set_constant_val(-1)
    for i,v in enumerate(f): c=c.set_coefficient_val(isl.dim_type.set,i,v)
    return c
def impose(C,f):
    N=C.add_constraint(inequality(f))
    return None if N.is_empty() else N

def states(A,C):
    """Cuts where either sorted digit changes. Read unshifted digit i and t-z digit j."""
    C=impose(C,sub(A[3],z))
    if C is None: return
    B=[zero]
    for a in A: B.append(add(B[-1],a))
    def walk(i,j,last,tot,C):
        # i=1..4, j=0..4. Unshifted next boundary B_i,
        # shifted next boundary B_j+z. End at B_4.
        u=B[i]; v=add(B[j],z)
        out=min(i+j,9-i-j)-1
        assert 0<=out<4
        for d,e,skip in [(u,v,True),(v,u,False)]:
            C1=impose(C,sub(e,d))
            if C1 is None: continue
            t=list(tot); t[out]=add(t[out],sub(d,last))
            if skip and i==4:
                yield tuple(t),C1
            else:
                yield from walk(i+int(skip),j+int(not skip),d,t,C1)
    yield from walk(1,0,zero,4*[zero],C)

def main():
    C=start
    for a in basis: C=impose(C,a)
    path=[(tuple(basis[:4]),C)]
    for i in range(3):
        path=[pair for A,C in path for pair in states(A,C)]
        print('cells',i+1,len(path))
    ids=[]
    for A,C in path:
        if list(A)==basis[:4]:
            bad=[i for i in range(4) if impose(C,sub(z,basis[i])) is not None]
            ids.append(bad)
    print('open fixed cells',len(ids),'exceptions',ids)
    assert ids and all(b==[] for b in ids)

if __name__=='__main__': main()
