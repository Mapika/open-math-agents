"""Finite-field checks of the complete projected operator, independent of global residues.

Arguments: bulk output directory, operator82.json, and a table with indices 0..82.
Both square-root embeddings are tested at each selected regular parameter value.
"""
import argparse
import json
from math import factorial
from pathlib import Path
import re
from flint import nmod_poly
from sympy.ntheory.residue_ntheory import sqrt_mod


def read_fraction(path):
    def terms(part):
        ans = []
        for term in re.findall(r'[+-]?[^+-]+',part.strip('()').replace(' ','')):
            sign = -1 if term.startswith('-') else 1
            term = term.strip('+-')
            coeff = re.match(r'\d+',term)
            def power(sym):
                mon = re.search(sym+r'(?:\*\*(\d+))?',term)
                return int(mon.group(1) or 1) if mon else 0
            ans.append((power('q'),power('s'),sign*int(coeff.group() if coeff else 1)))
        return ans
    num,den = path.read_text().split('/')
    return terms(num),terms(den)


def check(p,s,delta,rt2,weights,op,terms):
    const = lambda a:nmod_poly([a],p)
    q = nmod_poly([0,1],p)
    inv = lambda a:pow(int(a)%p,-1,p)
    def specialize(poly):
        a = [0]*(1+max(i for i,j,c in poly))
        for i,j,c in poly:
            a[i] += c*pow(s,j,p)
        return nmod_poly([x%p for x in a],p)
    def transform(A,B,invert,negate):
        if invert:
            n = max(A.degree(),B.degree())
            A,B = A.reverse(n),B.reverse(n)*q*q
        if negate:
            A,B = -A(-q),B(-q)
        g = A.gcd(B)
        return A//g,B//g
    def series(A,B,n):
        return (A*B.inverse_series_trunc(n)).truncate(n)
    def order(P):
        return next(i for i in range(len(P)) if P[i])
    def residue(A,B,N,D,point,at_infinity=False):
        # The input one-form is A/B times W(N/D). N=None gives the scalar form.
        if at_infinity:
            A,B = transform(A,B,True,False)
            # res at infinity = -res at 0 after the transform
            if N is not None:
                n = max(N.degree(),D.degree())
                N,D = N.reverse(n),D.reverse(n)
            A = -A
        else:
            t = q+point
            A,B = A(t),B(t)
            if N is not None:
                N,D = N(t),D(t)
        k = order(B) - order(A)
        if k<=0:
            return 0,None,0
        A = A.right_shift(order(A))
        B = B.right_shift(order(B))
        W = series(A,B,k)
        if N is None:
            return int(W[k-1]),None,0
        g = min(order(N),order(D))
        N,D = N.right_shift(g),D.right_shift(g)
        if not D[0]:
            h = series(D,N,k)
            val = const(0)
            for i in reversed(range(k)):
                val = ((val-factorial(i))*h).truncate(k)
            return int((W*val)[k-1]),None,0
        e = series(N,D,k); a=int(e[0])
        assert a
        t = e-a
        # Coefficients in the Taylor expansion of W(a+t) in the basis [1,W(a)].
        inverse = inv(a)
        scalar,func=0,1
        val0,val1=const(0),const(0); power=const(1)
        for i in range(k):
            val0 += scalar*power
            val1 += func*power
            scalar=(-scalar-(-1)**i*pow(inverse,i+1,p))*inv(i+1)%p
            func=-func*inv(i+1)%p
            power=(power*t).truncate(k)
        return int((W*val0)[k-1]),a,int((W*val1)[k-1])
    small=(1-s*s-delta)*inv(2*s)%p
    large=(1-s*s+delta)*inv(2*s)%p
    assert small*large%p==1
    inside={a%p for a in [0,s,-s,s*(1+rt2),s*(1-rt2),s*(-1+rt2),s*(-1-rt2),small,-small]}
    assert len(inside)==9
    found={}
    pp=s*s%p
    common=(pp-1)*inv(pp*(1+pp))%p
    def add(data,sign):
        a,mark,c=data
        found[None]=(found.get(None,0)+sign*a)%p
        if mark is not None:
            found[mark]=(found.get(mark,0)+sign*c)%p
    for i,(A,B) in enumerate(weights,3):
        A,B=map(specialize,(A,B))
        if i in (6,10):
            for point in inside:
                c,_,_=residue(A,B,None,None,point)
                if i==10:
                    add((c,None,0),1)
                else:
                    add((0,common,c),1)
        else:
            A,B=transform(A,B,i>=7,i in (4,8))
            if i in (3,4,7,8):
                N,D=q*(q+s),s*(q-s)
                for point in [-inv(s),large]:
                    add(residue(A,B,N,D,point),-1)
            else:
                N,D=q*q,const(s*s)
            add(residue(A,B,N,D,0,True),-1)
    target=0
    for n in range(-82,1):
        for j,row in enumerate(op):
            if n+j>=0:
                value=sum(c*pow(n,d,p) for d,c in enumerate(row))%p
                target+=value*terms[n+j]*pow(s,n+82,p)
    assert found[None]==target%p,(p,s,delta,'scalar',found[None],target%p)
    assert not any(c for d,c in found.items() if d is not None),(p,s,delta,found)
    return found[None]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ['directory','operator','table']:
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    weights=[read_fraction(args.directory/('bulkedge%d'%i)) for i in range(3,11)]
    op=json.loads(args.operator.read_text())
    with args.table.open() as f:
        terms=[int(next(f).split()[1]) for _ in range(83)]
    for p in (1009,10007,65537):
        rt2=int(sqrt_mod(2,p))
        tests=0
        for s in range(2,89):
            delta=sqrt_mod((s**4-6*s*s+1)%p,p)
            if not delta:
                continue
            for sign in (-1,1):
                check(p,s,int(sign*delta),rt2,weights,op,terms)
            tests+=1
            if tests==6: break
        assert tests==6
        print(f"p={p}: six specializations, both mixed-root embeddings, all passed.")

if __name__=='__main__':main()
