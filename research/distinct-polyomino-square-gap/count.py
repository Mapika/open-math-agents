"""Count free polyominoes by adjoining one edge neighbor at a time."""
def canonical(cells):
    images=[]
    for swap in (False,True):
        for sx in (-1,1):
            for sy in (-1,1):
                q=[(sx*y,sy*x) if swap else (sx*x,sy*y) for x,y in cells]
                x0=min(x for x,_ in q); y0=min(y for _,y in q)
                images.append(tuple(sorted((x-x0,y-y0) for x,y in q)))
    return min(images)
def neighbors(p):
    x,y=p
    return {(x+1,y),(x-1,y),(x,y+1),(x,y-1)}
def counts(maxsize):
    level={((0,0),)}
    yield len(level)
    for size in range(2,maxsize+1):
        enlarged=set()
        for key in level:
            s=set(key)
            for p in set.union(*(neighbors(x) for x in s))-s:
                enlarged.add(canonical(s|{p}))
        level=enlarged
        yield len(level)
if __name__=='__main__':
    c=list(counts(9))
    assert c==[1,1,2,5,12,35,108,369,1285]
    assert sum(c[:8])==533 and sum(i*p for i,p in enumerate(c[:8],1))==4007
    assert 4007+23*9+11==65**2 and (65**2+790-3)//9==556
    print(c)
