"""Two left corners and the three sites of the current layer."""
from itertools import product
rows = list(product(range(4), repeat=3))

def norm(s):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in s)

def initial(x):
    return (x, norm((0,1,0,2,1)))

def step(state,y):
    x, old = state
    a=list(old)+[5,6,7]
    def join(i,j):
        u,v=a[i],a[j]
        if u!=v:
            for k in range(len(a)):
                if a[k]==v:a[k]=u
    for i in range(3):
        for j in range(3):
            if (i==j or i==j+1) and x[i]==y[j]:
                join(2+i,5+j)
    keep=a[:2]+a[5:]
    if any(t not in keep for t in a[2:5]):return None
    return y, norm(keep)

def terminal(state):
    x,s=state
    if x[0]!=1 or x[2]!=3:return 0
    roots=(s[0],s[2],s[1],s[4])
    return int(all(s[2+i]==roots[c] for i,c in enumerate(x)))

def automaton():
    states=[initial((0,c,2)) for c in range(4)]
    lookup={s:i for i,s in enumerate(states)}; assert len(lookup)==4
    edges=[]
    for s in states:
        out=[]
        for y in rows:
            t=step(s,y)
            if t is not None:
                if t not in lookup:lookup[t]=len(states);states.append(t)
                out.append(lookup[t])
        edges.append(out)
    return states,edges

def values(states,edges):
    vec=[terminal(s) for s in states]
    result=[]
    for h in range(30):
        result.append(vec)
        vec=[sum(vec[j] for j in z) for z in edges]
    return result

if __name__=='__main__':
    s,e=automaton();v=values(s,e)
    print('state/transition counts:',len(s),sum(map(len,e)))
    print('width 1..17:',[sum(f[:4]) for f in v[:17]])
    coeff=(1,-12,63,-190,363,-456,377,-198,60,-8)
    residual=lambda n:[sum(c*v[n-1-i][k] for i,c in enumerate(coeff)) for k in range(len(s))]
    assert sum(residual(13)[:4])==0
    assert not any(residual(14))
    assert [sum(f[:4]) for f in v[1:12]]==[3,40,305,1622,6868,25036,82224,
        250208,718536,1972132,5220384]
    # Verify the sequence from the proposed closed form via the same recurrence.
    Q=lambda n: -314880-(139264*n)-26240*n*n-3280*n**3-160*n**4-16*n**5
    R=lambda n: 315315-79785*n+6615*n*n
    for n in range(4,13):assert 240*sum(v[n-1][:4])==Q(n)+2**n*R(n)
    def mul(f,g):
        a=[0]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g):a[i+j]+=x*y
        return a
    den=[1]
    for factor in [[1,-1]]*6+[[1,-2]]*3:den=mul(den,factor)
    assert den==list(coeff)
    f=[0]+[sum(x[:4]) for x in v]
    assert mul(den,f)[:13]==[0,0,3,4,14,-88,108,8,-98,60,9,-16,4]
    print('scalar width 13, all vector coordinates at width 14, and closed forms verified')
