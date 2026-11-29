"""Exact finite certificate for Knecht’s triangular sphinx frames, Python 3."""
from collections import Counter
from functools import cache
base={(1,1),(2,2),(4,1),(5,2),(7,1),(1,4)}
dirs=set()
for flip in [False,True]:
 s={(y,x) if flip else (x,y) for x,y in base}
 for rot in range(6):
  ox=min(x//3 for x,y in s); oy=min(y//3 for x,y in s)
  dirs.add(tuple(sorted((x-3*ox,y-3*oy) for x,y in s)))
  s={(-y,x+y) for x,y in s}
assert len(dirs)==12
tiles=[]
for shape in dirs:
 for j in range(4-max(y//3 for x,y in shape)):
  tiles.append(sum(1<<(8*(x//3)+2*(y//3+j)+x%3-1) for x,y in shape))
group=[[] for _ in range(8)]
for t in tiles:group[(t&-t).bit_length()-1].append(t)
@cache
def row(s):
 if (s&255)==255:return Counter([s>>8])
 hole=255^(s&255); i=(hole&-hole).bit_length()-1
 out=Counter()
 for t in group[i]:
  if not s&t:out.update(row(s|t))
 return out
def allincoming():
 crossing=[(t<<16)>>(-8*dx) for dx in [-1,-2] for t in tiles if t>>(-8*dx)]
 incoming=set()
 def rec(i,m):
  incoming.add(m>>16)
  for j in range(i,len(crossing)):
   if not m&crossing[j]:rec(j+1,m|crossing[j])
 rec(0,0);return incoming


def count(n):
 L=n+12
 cells=sorted(((3*i+b,3*j+b) for i in range(L) for b in (1,2) for j in range(L-i-(b==2)) if min(3*i+b,3*j+b,3*L-3*i-3*j-2*b)<12),key=lambda u:(2*u[0]+u[1],u))
 assert len(cells)==24*n+144
 ids={p:i for i,p in enumerate(cells)}
 ps=[[] for p in cells]
 for shape in dirs:
  anchor=min(shape,key=lambda u:(2*u[0]+u[1],u))
  for i,(x,y) in enumerate(cells):
   u,v=x-anchor[0],y-anchor[1]
   if u%3 or v%3: continue
   ii=[ids.get((a+u,b+v),-1) for a,b in shape]
   if min(ii)>=0:ps[i].append(sum(1<<(j-i) for j in ii))
 dp={0:1}; peak=0
 for place in ps:
  nxt=Counter()
  for s,v in dp.items():
   if s%2:nxt[s>>1]+=v
   else:
    for p in place:
     if not p&s:nxt[(p|s)>>1]+=v
  dp=nxt; peak=max(peak,len(dp))
 return dp.get(0,0),peak

def multiply(A,B):
    C={}
    for s,weights in A.items():
        values=Counter()
        for t,i in weights.items():
            for u,j in B[t].items():
                values[u]+=i*j
        C[s]=values
    return C

def strip_identity():
    S=allincoming()
    T={s:row(s) for s in S}
    assert len(S)==343 and all(set(row(s))<=S for s in S)
    powers=[{s:Counter([s]) for s in S}]
    for _ in range(18): powers.append(multiply(powers[-1],T))
    for s in S:
        for t in S:
            assert sum(c*powers[6+3*i][s][t] for i,c in
                       enumerate([1,-5,8,-5,1]))==0
    print("strip identity on 343 x 343 entries passed",flush=True)

def polynomial_times(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def main():
    strip_identity()
    denominator=[1]
    for f in [[1,-1]]*4+[[1,-3,1],[1,-18,1]]:
        denominator=polynomial_times(denominator,f)
    assert denominator==[1,-25,146,-375,506,-375,146,-25,1]
    numerator=[830,-6990,-37472,286400,-624638,657266,-364404,102636,-12524,432]
    zero=[]
    for n in range(68):
        a,peak=count(n)
        k,r=divmod(n,3)
        if r==1: assert a==180*k+216
        elif r==2: assert a==144
        else:
            zero.append(a)
            term=sum(c*zero[k-i] for i,c in enumerate(denominator[:k+1]))
            assert term==(numerator[k] if k<len(numerator) else 0)
        print(n,a,flush=True)

if __name__=="__main__": main()
