"""Construct the primitive order-seven operator using bounded-degree interpolation."""
from flint import fmpq_poly,fmpq
from functools import reduce
from math import factorial,prod,gcd,lcm
from fourrec import matrix
from pathlib import Path
import json,time
n=fmpq_poly([0,1]);one=fmpq_poly([1]);zero=fmpq_poly([])
r=7;deg=10*r+8
def interp(vs):
    ans=zero
    for i in range(len(vs)):
        ans+=Bs[i]*vs[0]
        vs=[b-a for a,b in zip(vs,vs[1:])]
    return ans
def det(rows):
    m=[row[:] for row in rows];last=one
    for i in range(len(m)-1):
        j=next((j for j in range(i,len(m)) if m[j][i]),None)
        if j is None:return zero
        if j!=i: m[i],m[j]=m[j],[-a for a in m[i]]
        pivot=m[i][i]
        for j in range(i+1,len(m)):
            for k in range(i+1,len(m)):
                v=m[j][k]*pivot-m[j][i]*m[i][k]
                m[j][k],rem=divmod(v,last);assert not rem
        last=pivot
    return m[-1][-1]
if __name__=='__main__':
    start=time.monotonic()
    Bs=[one]
    for i in range(1,deg+1):Bs.append(Bs[-1]*(n-(i-1))/i)
    tab=[matrix(k,r)*prod(k+j for j in range(1,r+1))**2 for k in range(deg+1)]
    M=[[interp([mat[i,j] for mat in tab]) for j in range(r+1)] for i in range(8)]
    at=tab[20].transpose().rref()[0]
    rows=[next(j for j in range(8) if at[i,j]) for i in range(r)]
    print('pivot rows',rows,'degrees',[[p.degree() for p in v] for v in M],time.monotonic()-start,flush=True)
    out=[]
    for j in range(r+1):
        sel=[[M[i][k] for k in range(r+1) if k!=j] for i in rows]
        out.append((-1)**j*det(sel))
        print('cofactor',j,out[-1].degree(),time.monotonic()-start,flush=True)
    g=reduce(lambda p,q:p.gcd(q),out)
    print('common degree',g.degree(),flush=True)
    out=[divmod(p,g)[0] for p in out]
    d=reduce(lcm,(int(p.denom()) for p in out))
    vals=[[int(c*d) for c in p] for p in out]
    cont=reduce(gcd,(abs(v) for row in vals for v in row))
    if vals[-1][-1]<0:cont=-cont
    vals=[[v//cont for v in row] for row in vals]
    for row in M:assert not sum(p*fmpq_poly(q) for p,q in zip(row,vals))
    Path('recurrence.json').write_text(json.dumps(vals,separators=(',',':'))+'\n')
    print('actual degrees',list(map(lambda x:len(x)-1,vals)),'bytes',Path('recurrence.json').stat().st_size)
