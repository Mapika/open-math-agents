"""Count the distinct vertices at a polygon order known to satisfy Shannon simplicity."""
from argparse import ArgumentParser
from math import comb
from flint import arb, ctx, fmpq, fmpz_poly


def count(n):
    assert n>=3 and n%2==1
    scale=2**64
    ctx.prec=192
    # C_j = 2*cos(pi*j/n). Every integer below differs from scale*C_j by <2.
    cosine=[]
    for j in range(2*n):
        x=2*scale*arb.cos_pi_fmpq(fmpq(j,n))
        a=int(x.mid().floor().unique_fmpz())
        assert (x-a).abs_upper()<2
        cosine.append(a)
    cyclotomic=fmpz_poly.cyclotomic(2*n)

    def sign(terms):
        estimate=sum(c*cosine[j%(2*n)] for j,c in terms)
        error=2*sum(abs(c) for j,c in terms)
        if abs(estimate)>error:
            return 1 if estimate>0 else -1
        coeff=[0]*(2*n)
        for j,c in terms:
            coeff[j%(2*n)]+=c
            coeff[-j%(2*n)]+=c
        if not fmpz_poly(coeff)%cyclotomic:
            return 0
        # A nonzero interval can always be separated by increasing precision.
        old=ctx.prec
        try:
            while True:
                value=sum(2*c*arb.cos_pi_fmpq(fmpq(j,n)) for j,c in terms)
                if value>0:return 1
                if value<0:return -1
                ctx.prec*=2
        finally:ctx.prec=old

    incidences=tangencies=0
    for d in range(1,(n+1)//2):
        for e in range(d,(n+1)//2):
            # h*pi/n is the smaller angular separation of the two midpoints.
            angles=range(2 if d==e else (e-d)%2,n+1,2)
            def first(threshold,strict):
                lo,hi=0,len(angles)
                while lo<hi:
                    i=(lo+hi)//2; h=angles[i]
                    terms=[(2*d,2),(2*e,2),(h+d+e,-1),(h-d-e,-1),
                           (h+d-e,-1),(h-d+e,-1),(d-e,-2*threshold),(d+e,2*threshold)]
                    s=sign(terms)
                    if s>0 or (s==0 and not strict): hi=i
                    else: lo=i+1
                return lo
            def weight(i):
                if i==len(angles):return 0
                return 2*(len(angles)-i)-int(angles[i]==0)-int(angles[-1]==n)
            low,low_strict=weight(first(-1,False)),weight(first(-1,True))
            high,high_strict=weight(first(1,False)),weight(first(1,True))
            total=n*(low+low_strict-high-high_strict)
            tangent=n*(low-low_strict+high-high_strict)
            divisor=2 if d==e else 1
            assert total%divisor==0 and tangent%divisor==0
            incidences+=total//divisor;tangencies+=tangent//divisor
    return incidences-n*(comb(n-1,2)-1),incidences,tangencies


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('n',nargs='+',type=int)
    for n in parser.parse_args().n:print(n,*count(n),flush=True)
