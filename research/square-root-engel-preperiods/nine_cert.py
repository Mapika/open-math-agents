"""Exact integer trace tests for a fixed ninth complete quotient; uses odd_cert.py."""
from math import lcm
from odd_cert import K, QQ, R, u, y, D, part, reciprocal, threshold, finite

def symmetric_product(poly, other, add_transpose=False):
    coeffs={}
    for (k,), a in poly.items():
        for (j,), b in other.items():
            t=k-j
            coeffs[t]=coeffs.get(t,0)+a*b
            if add_transpose: coeffs[-t]=coeffs.get(-t,0)+a*b
    assert all(c==coeffs.get(-t,0) for t,c in coeffs.items())
    val=R(coeffs.get(0,0))
    for j in range(1,max(coeffs)+1):
        while len(D)<=j:D.append(y*D[-1]-D[-2])
        val+=coeffs.get(j,0)*D[j]
    return val

def horner(coeff,z):
    ans=0
    for c in coeff:ans=ans*z+c
    return ans

def finite_branch(f, r, m, lim):
    # Test trace integrality by exact integer substitution in A(Y)/B(Y).
    a=symmetric_product(f.numer,f.denom,True)
    b=symmetric_product(f.denom,f.denom)
    den=lcm(*(c.denominator for g in (a,b) for c in g.values()))
    ca,cb=([int(g.get((k,),0)*den) for k in range(g.degree(),-1,-1)] for g in (a,b))
    tried=passed=0
    for Y in range(129+(r-129)%m,lim+1,m):
        tried+=1
        v=horner(cb,Y)
        assert v
        if horner(ca,Y)%v==0:
            passed+=1
            assert finite(Y,9),Y
    return tried,passed

def main():
    nodes=[((u-1)/2,1,2)]; B=2
    for level in range(1,8):
        children=[]
        for f,start,step in nodes:
            p,lift,sgn=part(f)
            cp=p.compose(y,start+step*y)
            mod=lcm(*(c.denominator for (j,),c in cp.items() if j))
            for a in range(mod):
                val=cp(a); frac=QQ(val.numerator%val.denominator,val.denominator)
                digit=lift-frac-int(frac==0 and sgn<0)
                lo,hi=f-digit,digit+1-f
                assert all(e.numer.LC*e.denom.LC>0 for e in (lo,hi))
                B=max(B,threshold(lo),threshold(hi))
                children.append((digit/lo,start+a*step,step*mod))
        nodes=children
    assert B<=128 and len(nodes)==52
    total=filtered=0
    max_cutoff=0
    for f,r,m in nodes:
        conj=reciprocal(f.numer)/reciprocal(f.denom)
        trace=f+conj
        limits=[]
        for val in (trace,-trace**2/(f*conj)):
            p,lift,sgn=part(val)
            delta=val-lift
            if not delta:continue
            den=lcm(*(c.denominator for c in p.compose(y,r+m*y).values()))
            comp=1-K(den)*sgn*delta
            assert comp.numer.LC*comp.denom.LC>0
            limits.append(max(threshold(delta),threshold(comp)))
        lim=min(limits)
        a,b=finite_branch(f,r,m,lim)
        total+=a;filtered+=b
        max_cutoff=max(max_cutoff,lim)
    assert [t for t in range(5,129,2) if not finite(t,9)]==[7]
    print('cells',len(nodes),'max threshold',max_cutoff,'tested',total,'integral trace',filtered,'small exception 7')

if __name__=='__main__':main()
