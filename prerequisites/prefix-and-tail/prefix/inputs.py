"""Dyadic parameters for the finite packet calculation."""
import constants as c
from pathlib import Path
c.S=1<<448
# For l=1131, the lags j=l-1-h have coefficient r^(l-1)/q times beta^h.
beta=c.inv(c.mul(c.q,c.r))
long=c.mul(c.power(c.r,1130),c.z)
small=[]
for j in range(1,23):
    coeff=c.pt(0)
    for lag,d in [(2,-1),(3,1),(5,1),(23,1)]:
        if j<lag: coeff=c.add(coeff,c.mul(c.pt(d),c.power(c.z,lag-j)))
    small.append(c.rounded(c.mul(coeff,c.power(c.r,j))))
Path("params.txt").write_text("\n".join(map(str,[c.rounded(c.r),c.rounded(beta),c.rounded(long),*small]))+"\n")
