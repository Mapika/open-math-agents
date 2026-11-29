"""Verify every polynomial coefficient of the all-n telescoping identity."""
from functools import lru_cache
from pathlib import Path
import json
import sympy as sy
from flint import fmpq_poly
from terms import inventory
from fourrec import matrix

def verify_jacobian():
    x,y,z=sy.symbols('x y z')
    H=(1+x)*(1+y); U=1-x-z; V=1-x-x*y/z
    # Exponents of x=BD, y=AC, z=BC^2/A in (A,B,C,D).
    M=sy.Matrix([[0,1,0,1],[1,0,1,0],[-1,1,2,0]])
    units=[U/H,1/H,V/H,1/H]
    K=sy.eye(4)+sy.Matrix([[s*sy.diff(f,s)/f for s in [x,y,z]] for f in units])*M
    det=sy.polys.matrices.DomainMatrix.from_Matrix(K).to_field().det().as_expr()
    G=sum(g*x**r*y**s*z**w for r,s,w,g in inventory)
    assert sy.cancel(H*U*V*det-G)==0

@lru_cache(None)
def source(a,b,c,d):
    if min(a,b,c,d)<0 or a+3*b-c-3*d<0:return 0
    if a+b+c+d==0:return 1
    return (source(a-1,b,c,d)+source(a,b-1,c,d)
            +source(a,b,c-1,d)+source(a,b,c,d-1))

def verify():
    verify_jacobian()
    raw=json.loads(Path(__file__).with_name('recurrence.json').read_text())
    op=list(map(fmpq_poly,raw))
    assert len(op)==8 and all(p.degree()==63 for p in op)
    assert all(c>0 for c in raw[-1])
    # Degree <= 78+63 after multiplying by ((N+1)...(N+7))^2.
    for N in range(142):
        M=matrix(N,7)
        for row in range(8):
            assert sum(M[row,i]*op[i](N) for i in range(8))==0
    # The factorial telescope is used for N>=10 only.
    seq=[source(i,i,i,i) for i in range(17)]
    for N in range(10):
        assert sum(op[i](N)*seq[N+i] for i in range(8))==0
    print('exact Jacobian; 8 polynomial identities of degree <= 141; n=0..9 original source; positive leading coefficient: PASS')
if __name__=='__main__':verify()
