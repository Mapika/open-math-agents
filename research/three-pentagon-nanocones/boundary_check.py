"""Independent determinant/finite-coefficient replay of the Hilbert computation."""
import pathlib
import subprocess
from series import branches, n, h, x, j, y, eq
def allrows(e):
    yield from branches(e)
    s,t=n+h,n+e-h
    I=[n-1,h,t-1]+eq(j)
    yield I+eq(s-x-x)+[y-1,x-y,t-1-y]
    z=[y,s-y-y-1,y,t-1,t-1]
    yield I+eq(x)+z+[z[(i+2)%5]+z[(i+3)%5]-z[i] for i in range(5)]
    yield I+eq(s-x-x)+eq(y)+[x-t]
data=''
for e in (0,1):
    for box in allrows(e):
        H=sorted({tuple(v) for v in box if any(v)})
        data+=str(len(H))+'\n'+''.join(' '.join(map(str,r))+'\n' for r in H)
print(subprocess.run(['./rays'],input=data,text=True,capture_output=True,check=True).stdout,end='')
subprocess.run(['./finite'],check=True)
