"""Explicit paths on a zero-based square, ordered by visit."""
def even(n):
    if n == 2:
        return [(0, 0), (1, 0), (1, 1), (0, 1)]
    cells = []
    for y in range(n):
        x = y % 2
        cells.append((x, y))
        if y != n - 1:
            cells.append((1-x, y))
    for x in range(2, n):
        y = n - 1 - x % 2
        cells.append((x, y))
        if x != n-1:
            cells.append((x, 2*n-3-y))
    return cells + [(n-1-x, n-3-y) for x, y in even(n-2)]

def odd(n):
    if n == 1:
        return [(0,0)]
    m = n//2
    cells = [(0,1),(0,0),(1,0),(1,1)]
    for row in range(m):
        eps = (-1)**row
        x, y = cells[-1]
        for col in range(m-1):
            cells.extend([(x+eps,y),(x+eps,y-1),(x+2*eps,y-1),(x+2*eps,y)])
            x += 2*eps
        cells.extend([(x+eps,y),(x+eps,y+1),(x,y+1)])
        if row < m-1:
            cells.append((x,y+2))
    return cells

if __name__ == '__main__':
    for n in range(1,101):
        w=(odd if n%2 else even)(n)
        assert len(w) == (1 if n==1 else n*n-2*n+4 if n%2 else n*n-n+2)
        assert len(w) == len(set(w)) and all(0<=min(x,y)<=max(x,y)<n for x,y in w)
        d=[(abs(x-X),abs(y-Y)) for (x,y),(X,Y) in zip(w,w[1:])]
        assert all(a+b==1 for a,b in d) and all(u!=v for u,v in zip(d,d[1:]))
    print('All constructions verified on 1..100.')
