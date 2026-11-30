"""Exact support calculation for the prime-power Smith bounds. Python 3, no dependencies."""
from itertools import combinations

def plus(f, g, scalar=1):
    out = dict(f)
    for exponent, coefficient in g.items():
        out[exponent] = out.get(exponent, 0) + scalar * coefficient
        if not out[exponent]:
            del out[exponent]
    return out

def times(f, g):
    out = {}
    for a, u in f.items():
        for b, v in g.items():
            exponent = tuple(x+y for x,y in zip(a,b))
            out[exponent] = out.get(exponent,0) + u*v
    return {a:s for a,s in out.items() if s}

def variable(i, sign):
    return {tuple(sign*int(j==i) for j in range(6)):1}

def det(a,b):
    return plus(times(plus(a[1],a[0],-1),plus(b[2],b[0],-1)),
                times(plus(a[2],a[0],-1),plus(b[1],b[0],-1)),-1)

def residual():
    u,v,g=[],[],[]
    for i in (0,2,4):
        x,y,X,Y=variable(i,1),variable(i+1,1),variable(i,-1),variable(i+1,-1)
        u.append(plus(X,Y))
        v.append(plus(x,y))
        g.append(plus(times(x,Y),times(y,X)))
    d,s,t=det(u,v),det(g,v),det(u,g)
    return plus(times(plus(plus(s,s),times(v[0],d),-1),t),
                times(d,plus(times(g[0],d),times(u[0],s),-1)))

if __name__=='__main__':
    f=residual()
    assert len(f)==657 and all(sum(a)==0 for a in f)
    bound=max(sum((x-y)**2 for x,y in zip(a,b)) for a,b in combinations(f,2))
    assert bound==40
    print('monomials',len(f),'largest squared difference',bound)
