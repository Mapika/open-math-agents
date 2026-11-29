"""Exact finite arithmetic underlying the four profile states and residue table."""
W=(1,1,2,4,8)
B=tuple(-sum(w*2**(i-2*a) for a,w in enumerate(W) if 0<=i-2*a<4)%16 for i in range(12))
assert B==(15,14,11,6,10,4,4,8,8,0,0,0)
states=[(2,2,4,8),(14,14,12,8),(10,2,12,8),(6,14,4,8)]
def at(v,j):
    return v[j] if 0<=j<len(v) else 0
def transfer(v,e):
    a=tuple(sum(c*at(v,2*j+e-i) for i,c in enumerate(B))%16 for j in range(6))
    assert a[4:]==(0,0)
    return a[:4]
assert [[states.index(transfer(v,e)) for e in (0,1)] for v in states]==[[1,2],[0,3],[3,2],[2,3]]
def first_residue(d,v):
    a=d//2
    w=transfer(v,d%2)
    u=transfer(w,a%2)
    tail=sum(at(w,a-j) for j in range(1,a+1))+u[0]
    def f(j): return at(v,d-j)+at(w,a-j)+at(u,1-j)
    return (-14+tail-sum(2**j*f(j) for j in (1,2,3)))%16
out=[[first_residue(d,v) for v in states] for d in range(4,8)]
assert out==[[8,12,8,12],[12,8,12,8],[4,0,4,0],[0,4,0,4]]
print(out)
