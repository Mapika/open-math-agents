"""Exclude all Pisot degrees <= degree by a certified short vector bound."""
import sys
from flint import fmpz, fmpz_mat, arb, arb_mat, ctx
from time import monotonic
d=int(sys.argv[1]) if len(sys.argv)>1 else 40
qbits=int(sys.argv[2]) if len(sys.argv)>2 else 2*d*d
ctx.prec=qbits+5*d+200
qscale=1<<qbits
a,b=fmpz(4),fmpz(15)
for _ in range(qbits+4*d+256):
    a,b=b,b*b//a+1
theta=(arb(b)/a).union(arb(b+1)/a)
assert arb(3)<theta<arb(4)
scale=arb(qscale)
w=[(scale*theta**i).mid().floor().unique_fmpz() for i in range(d+1)]
assert all(abs(scale*theta**i-w[i])<2 for i in range(d+1))
print('start',d,qbits,flush=True)
rows=[[int(i==j) for j in range(d+1)]+[w[i]] for i in range(d+1)]
L=fmpz_mat(rows)
time=monotonic()
B,T=L.lll(transform=True)
assert B==T*L and abs(T.det())==1
print('finished LLL',round(monotonic()-time,2),flush=True)
# Ball Cholesky; every vector has a component of size >= its last nonzero
# integer combination coefficient times the corresponding orthogonal length.
G=arb_mat(B*B.transpose())
U=[[arb(0)]*i for i in range(d+1)]
norms=[]
for i in range(d+1):
    for j in range(i):
        U[i][j]=(G[i,j]-sum(U[i][k]*U[j][k]*norms[k] for k in range(j)))/norms[j]
    norm=G[i,i]-sum(U[i][k]**2*norms[k] for k in range(i))
    assert norm>0
    norms.append(norm)
bound=5*(1<<d)
smallest=min(float(v.lower().log()/(2*arb(2).log())) for v in norms)
assert all(v > (3*bound)**2 for v in norms)
print('minimum log2 Gram-Schmidt length',smallest,'> log2(3*5*2^d)',flush=True)
