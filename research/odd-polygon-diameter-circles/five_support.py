from collections import Counter
from itertools import combinations

def plus(*fs):
    t=Counter()
    for f in fs:t.update(f)
    return {v:c for v,c in t.items() if c}

def scale(f,a):return {v:a*c for v,c in f.items()}
def multiply(f,g):
    t=Counter()
    for a,u in f.items():
        for b,v in g.items():t[tuple(x+y for x,y in zip(a,b))]+=u*v
    return {v:c for v,c in t.items() if c}

def support():
    # All five coordinates retained, so every support exponent sums to zero.
    def mon(i,s):return {tuple(s*int(j==i) for j in range(5)):1}
    a,b,c,e,f=[mon(i,1) for i in range(5)]
    A,B,C,E,F=[mon(i,-1) for i in range(5)]
    u=plus(a,b,c,scale(multiply(multiply(b,c),A),-1))
    v=plus(A,B,C,scale(multiply(multiply(B,C),a),-1))
    return plus(multiply(u,v),scale(multiply(plus(E,F),u),-1),scale(multiply(plus(e,f),v),-1),scale(plus(multiply(e,F),multiply(f,E)),2))

if __name__=='__main__':
    s=support()
    dif={tuple(x-y for x,y in zip(a,b)) for a in s for b in s}
    print('support',len(s),'lengths',Counter(sum(t*t for t in x) for x in s),'differences',len(dif),'maxnorm2',max(sum(t*t for t in x) for x in dif))
    assert len(s) == 23 and s[(0,)*5] == 4
    assert all(sum(x)==0 for x in s)
    assert max(sum(t*t for t in x) for x in s) == 6
    assert max(sum(t*t for t in x) for x in dif) == 24
