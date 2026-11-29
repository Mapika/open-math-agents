import itertools
S=[(a,b) for a in range(8) for b in range(8) if a.bit_count()==b.bit_count()]
def T(x,y):
 e,d=x;E,D=y
 if (d<<2)&E or (e<<2)&D:return 0
 a=[i for i in range(5) if not ((d<<2)|E)&(1<<i)]
 b=[i for i in range(5) if not ((e<<2)|D)&(1<<i)]
 return sum(all(abs(i-j)<=1 for i,j in zip(a,p)) for p in itertools.permutations(b))
M=[[T(x,y) for y in S] for x in S]
v=[1]+[0]*19
vectors=[v]
for _ in range(3):
 v=[sum(row[j]*x for row,x in zip(M,v)) for j in range(20)]
 vectors.append(v)
assert [v[0] for v in vectors]==[1,8,181,3567]
assert vectors[3]==[19*b+16*a for a,b in zip(vectors[1],vectors[2])]
print(vectors[1:])
