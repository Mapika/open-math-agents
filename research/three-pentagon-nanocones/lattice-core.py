"""Construct the side-n, pentagon-offset-r physical rotation-fixed filling."""
from collections import defaultdict
from itertools import pairwise
import sys

directions = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
centroid_order = {p:i for i,p in enumerate(((2,-1),(1,1),(-1,2),(-2,1),(-1,-1),(1,-2)))}

def construct(n,r):
    assert 0<=r<n
    # Vertices of the unit-step boundary in positive orientation.
    x=y=0
    rim=[]
    for (dx,dy),length in zip(directions,(r,n-r)*3):
        for _ in range(length):
            rim.append((x,y));x+=dx;y+=dy
    assert (x,y)==(0,0) and len(set(rim))==3*n
    corners=[rim[0]]
    pos=0
    for length in (r,n-r)*3:
        pos+=length
        if length and pos<len(rim):corners.append(rim[pos])
    assert len(set(corners)) in (3,6)
    def inside(tri):
        sx,sy=map(sum,zip(*tri))
        # Centroid is strictly inside on each of the three/six bounding lines.
        for (a,b),(u,v) in pairwise(corners+corners[:1]):
            if (u-a)*(sy-3*b)-(v-b)*(sx-3*a)<=0:return False
        return True
    triangles=[]
    for i in range(min(a for a,b in rim)-1,max(a for a,b in rim)+1):
        for j in range(min(b for a,b in rim)-1,max(b for a,b in rim)+1):
            triples=[((i,j),(i+1,j),(i,j+1)),((i+1,j+1),(i,j+1),(i+1,j))]
            triangles.extend(tri for tri in triples if inside(tri))
    triangles_at=defaultdict(list)
    incident=defaultdict(list)
    L=6*n+3
    for k,tri in enumerate(triangles,L):
        sx,sy=map(sum,zip(*tri))
        for a,b in tri:
            triangles_at[a,b].append((centroid_order[(sx-3*a,sy-3*b)],k))
        for e in pairwise(tri+tri[:1]):incident[frozenset(e)].append(k)
    fans={z:[k for _,k in sorted(ls)] for z,ls in triangles_at.items()}
    root=tuple(reversed(range(L)))
    faces=[root]
    at=0
    for j,z in enumerate(rim):
        start,=incident[frozenset((z,rim[(j+1)%len(rim)]))]
        stop,=incident[frozenset((z,rim[j-1]))]
        fan=fans[z]
        k=fan.index(start)
        fan=fan[k:]+fan[:k]
        assert fan[-1]==stop
        step=3 if j%n==0 else 2
        faces.append(tuple((at+i)%L for i in range(step+1))+tuple(fan))
        at+=step
    assert at==L
    deep=set(fans)-set(rim)
    faces.extend(tuple(fans[z]) for z in sorted(deep))
    assert all(len(fans[z])==6 for z in deep)
    # Reconstruct the integer dart system before counting faces/vertices.
    face={}
    for poly in faces:
        assert len(poly)==len(set(poly))
        for a,b,c in zip(poly,poly[1:]+poly[:1],poly[2:]+poly[:2]):
            assert a!=b and (a,b) not in face
            face[a,b]=(b,c)
    assert set(face)=={(v,u) for u,v in face}
    turn={d:face[d[::-1]] for d in face}
    by_vertex=defaultdict(set)
    for d in turn:by_vertex[d[0]].add(d)
    for outgoing in by_vertex.values():
        p=min(outgoing);reach=set()
        while p not in reach:reach.add(p);p=turn[p]
        assert reach==outgoing
    assert len(by_vertex)+len(faces)==len(face)//2+2
    assert len(triangles)==n*n+2*r*(n-r)
    assert len(deep)==(n-1)*(n-2)//2+r*(n-r)
    assert [j for j in range(3*n) if len(faces[1+j])==5]==[r,r+n,r+2*n]
    return len(triangles),len(deep),faces

if __name__=='__main__':
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 20
    for n in range(1,limit+1):
        counts=[construct(n,r)[1] for r in range(n)]
        print(n,*counts)
