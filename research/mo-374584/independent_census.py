from collections import Counter
from itertools import permutations
from math import comb, factorial

def rows(a, maximum=None):
    if not a:
        yield ()
        return
    for s in range(1,min(maximum or a,a)+1):
        for rest in rows(a-s,s):
            yield (s,)+rest

def partitions(a):
    def extend(word,k):
        if len(word)==a:
            yield tuple(word)
            return
        for j in range(k+1):
            yield from extend(word+[j],max(k,j+1))
    yield from extend([],0)

def admissible(word):
    masks={0}
    for b in set(word):
        edges=[1<<i for i,v in enumerate(word) if v==b]
        masks|={x|e for e in edges for x in masks}
    return masks

def scores(R,n):
    points=[sum((-1)**(k-j)*comb(k,j)*c*factorial(n-k) for k,c in R.items() if k>=j) for j in range(n+1)]
    return points,[sum(points[j:]) for j in range(n+1)]

def exact(word,n):
    return Counter(sum(p[i]==j for i,j in word) for p in permutations(range(n)))

tails={}
local={}
diag={}
cache={}
examples={}
localexamples={}
counts={}
for a in range(9):
    cols=[(w,admissible(w)) for w in partitions(a)]
    count=0
    for shape in rows(a):
        x=tuple(i for i,s in enumerate(shape) for _ in range(s))
        left=admissible(x)
        for y,right in cols:
            if len(set(zip(x,y)))<a:continue
            count+=1
            delta=max(shape+(max(Counter(y).values(),default=0),))
            R=Counter(m.bit_count() for m in left&right)
            key=tuple(R[k] for k in range(a+1))
            for n in range(a,9):
                if (key,n) not in cache:cache[key,n]=scores(R,n)
                points,T=cache[key,n]
                if delta+a<=n+2 and points[1:]:
                    v=points[1]-2*points[0]
                    if v>local.get(n,-10**9):
                        local[n]=v
                        localexamples[n]=tuple(zip(x,y))
                for r in range(3,a+1):
                    idx=(n,a,r)
                    if delta<=1:
                        diag[idx]=T[r]
                    elif T[r]>tails.get(idx,-1):
                        tails[idx]=T[r]
                        examples[idx]=tuple(zip(x,y))
    counts[a]=count
print('simple representation counts',counts, 'signatures',len({k for k,n in cache}))
print('n a followed by r>=3 nonmatching:diagonal')
for n in range(3,9):
    for a in range(3,n+1):
        print(n,a,' '.join(f'{tails[n,a,r]}:{diag[n,a,r]}' for r in range(3,a+1)))
print('local maxima',local,'examples',localexamples)
for n,word in localexamples.items():
    S=exact(word,n); assert S[1]-2*S[0]==local[n]
for (n,a,r),word in examples.items():
    S=exact(word,n); assert sum(c for k,c in S.items() if k>=r)==tails[n,a,r]
print('winner representatives all verified by direct permutations')
print('exception witnesses')
for idx in sorted(tails):
    if tails[idx]>=diag[idx]:
        print(idx,tails[idx],diag[idx],examples[idx])
