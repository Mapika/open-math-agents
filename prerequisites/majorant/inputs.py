"""Generate certified dyadic inputs for the signed third contribution."""
from pathlib import Path
import constants as c

c.S=1<<224
powers=[c.rounded(c.neg(c.mul(c.power(c.r,j),c.R[j]))) for j in range(1,1131)]
vals=[c.rounded(c.r),c.rounded(c.inv(c.mul(c.q,c.r))),*powers]
Path('q224.txt').write_text('\n'.join(map(str,vals))+'\n')
