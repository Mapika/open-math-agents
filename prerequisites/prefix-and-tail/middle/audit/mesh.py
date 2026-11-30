"""Independent 144-bit fixed-radius mesh proof for packet selection and edge costs."""
from bisect import bisect_left
from flint import arb as A, ctx
ctx.prec=144
D=6853380
M=6852224
assert D==M+1156
# The positive-axis logarithm is decreasing on the whole radius interval.
all_u=(-A(3)/1000).union(A(4)/10000)
assert 1130*(1130*all_u).exp() > all_u.exp()+(-all_u).exp()
assert (-A(3)/1000).exp()>A(9)/10
assert (A(4)/10000).exp()<A('1.000605424862')
assert 5+2*A('.003').exp()+sum((e*A('.0004')).exp() for e in (2,4,22,1130))<12
radii=range(-6000,801)
step=2000000
def data(i):
    u=A(i)/step
    r=u.exp()
    powers=[(e*u).exp() for e in (2,4,22,1130)]
    b=5+r-1/r-sum(powers)
    bn=5-r+1/r-sum(powers)
    mu=(sum(e*v for e,v in zip((2,4,22,1130),powers))-r-1/r)/b
    return (u,b,bn,mu,b.log(),min(b.lower(),bn.lower()).log())
table=[data(i) for i in radii]
guessmu=[float(row[3]) for row in table]
def clip(i):
    return min(max(i,0),len(table)-1)
def bracket(z):
    lo=clip(bisect_left(guessmu,float(z.lower()))-2)
    hi=clip(bisect_left(guessmu,float(z.upper()))+1)
    if table[lo][3]<z and z<table[hi][3]:
        return lo,hi
def exponent(k,f,j,u,b):
    return -(k+j)*b - ((k+j)*1156+(f-j)*D)*u
def corner_bound(k,f,j):
    z=1156+(f-j)*D/(k+j)
    ix=bracket(z)
    if ix is None:
        return None
    lo,hi=ix
    # The log is decreasing (mu>0 everywhere on this mesh):
    # enclose with a rectangle whose dimensions are independent.
    u=table[lo][0].union(table[hi][0])
    lb=table[lo][4].union(table[hi][4])
    return exponent(k,f,j,u,lb).lower()
def candidate(k,kl,kh,f,fl,fh,j):
    z=1156+(f-j)*D/(k+j)
    ix=bracket(z)
    if ix is None:
        return None
    _,hi=ix
    u,_,bn,*_=table[hi]
    if u>0 and not (4*(kh+j)*u.sinh()/bn<A(1350).log()):
        return None
    # inf of affine functions of k,f is concave, hence min over a rectangle
    # is bounded below by the least of the four corner values.
    vals=[corner_bound(kk,ff,j) for kk in (kl,kh) for ff in (fl,fh)]
    assert None not in vals
    return min(vals).lower()
def exterior(k,f,j):
    est=float(1156+((f-j)*D/(k+j)).mid())
    idx=clip(bisect_left(guessmu,est))
    if j<=0: idx=max(idx,6020)
    else: idx=min(idx,5980)
    u=table[idx][0]
    # grid index gives exactly signed distance >=20 equalling |u|>=1e-5.
    assert (idx>=6020 if j<=0 else idx<=5980)
    return exponent(k,f,j,u,table[idx][5]).upper()

low=(13700000000+M+4)//D
high=(69000000000+M+4)//D
assert (low,high)==(2000,10069)
overall=1e6
minref=0
count=0
for kl in range(low,high+1,19):
    kh=min(kl+18,high)
    k=A(kl).union(A(kh))
    for fi in range(257):
        fl=A(fi)/257
        fh=A(fi+1)/257
        f=fl.union(fh)
        refs=[candidate(k,kl,kh,f,fl,fh,j) for j in (0,1)]
        assert any(p is not None for p in refs)
        p=max(v for v in refs if v is not None)
        assert p>-3900
        minref=min(minref,float(p))
        for j in ((-1 if refs[0] is not None else 0),(2 if refs[1] is not None else 1)):
            gap=p-exterior(k,f,j)
            assert gap>21,(kl,fi,j,gap)
            overall=min(overall,float(gap.lower()))
        count+=1
print(count,'boxes, minimum log gap',overall,'minimum packet exponent',minref)
