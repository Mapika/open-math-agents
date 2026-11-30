"""Generate certified Q160 weights for two passes of the same stable filter."""
import constants as c
from pathlib import Path
c.S=1<<160
weights=[c.rounded(c.neg(c.mul(c.power(c.r,j),c.R[j]))) for j in range(1,1131)]
Path('q160.txt').write_text('\n'.join(map(str,[c.rounded(c.r),*weights]))+'\n')
