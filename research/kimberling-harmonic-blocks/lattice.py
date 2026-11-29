"""Exclude bounded-degree monic algebraic growth constants by exact lattice arithmetic."""
from flint import fmpz_mat
from blocks import powers
from time import monotonic
from pathlib import Path
import sys
def certify(shift, degree, bits):
    d=degree+1
    n,alpha=powers(shift,d,bits)
    print('exact harmonic endpoints',shift,n,'bits',bits,flush=True)
    basis=fmpz_mat([[int(i==j) for j in range(d)]+[alpha[i]] for i in range(d)])
    reduced,change=basis.lll(transform=True)
    assert change* basis==reduced and abs(change.det())==1
    # Gram determinant ratios equal the squared lengths of Gram-Schmidt vectors.
    # Fraction-free symmetric elimination gives all leading principal minors at once.
    gram=reduced*reduced.transpose()
    old=1
    limit=2*25**degree
    for i in range(d):
        p=gram[i,i]
        assert p>limit*old,(shift,i,degree)
        for j in range(i+1,d):
            for k in range(j,d):
                x=gram[j,k]*p-gram[j,i]*gram[i,k]
                q,r=divmod(x,old)
                assert not r
                gram[j,k]=gram[k,j]=q
        old=p
    return n
if __name__=='__main__':
    shift,degree,bits=map(int,sys.argv[1:])
    t=monotonic();n=certify(shift,degree,bits)
    print('pass',shift,degree,bits,n,'seconds',round(monotonic()-t,2),flush=True)
