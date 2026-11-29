"""Count A146126 from local groups and nine sliding windows, n >= 13."""
from collections import Counter, defaultdict
from functools import cache
from math import comb

UNIT = ((1,0),(-1,0),(0,1),(0,-1))
NEAR = tuple((i,j) for i in range(-2,3) for j in range(-2,3) if abs(i)+abs(j)<=2)
ONES = sum(1 << (4*i) for i in range(9))
GUARD = 8*ONES

def canonical(points):
    low_x = min(x for x,y in points)
    low_y = min(y for x,y in points)
    return tuple(sorted((x-low_x,y-low_y) for x,y in points))

def shapes():
    frontier = {((0,0),)}
    for k in range(2,6):
        frontier = {canonical((*shape,(x+dx,y+dy))) for shape in frontier
                    for x,y in shape for dx,dy in NEAR if (x+dx,y+dy) not in shape}
        for shape in sorted(frontier):
            if all(any((x+dx,y+dy) in shape for dx,dy in UNIT) for x,y in shape):
                yield shape

def logarithm(n):
    side = n-2
    weight = {(x,y):sum(1 << (4*(3*i+j)) for i in range(3) for j in range(3)
                        if i<=x<i+side and j<=y<j+side)
              for x in range(n) for y in range(n)}
    twice_log = Counter()
    small = {}
    containing = defaultdict(list)
    for shape in shapes():
        height = max(x for x,y in shape)+1
        width = max(y for x,y in shape)+1
        for i in range(n-height+1):
            for j in range(n-width+1):
                cells = frozenset((i+x,j+y) for x,y in shape)
                adjacent = {(x+dx,y+dy) for x,y in cells for dx,dy in UNIT} & weight.keys()
                if any(all((x+dx,y+dy) not in weight or (x+dx,y+dy) in cells
                           for dx,dy in UNIT) for x,y in adjacent-cells):
                    continue
                signature = sum(weight[c] for c in cells)
                twice_log[signature] += 2
                if len(cells) <= 3:
                    small[cells] = signature
                    for c in cells:
                        containing[c].append(cells)
    for cells, signature in small.items():
        incompatible = {other for x,y in cells for dx,dy in NEAR
                        for other in containing.get((x+dx,y+dy),())
                        if len(cells)+len(other)<=5}
        for other in incompatible:
            twice_log[signature+small[other]] -= 1
    return {w:c for w,c in twice_log.items() if c}

def count(n):
    polynomial = logarithm(n)
    candidates = [[(w,c*((w>>(4*j))%16)) for w,c in polynomial.items() if (w>>(4*j))%16]
                  for j in range(9)]
    @cache
    def coefficient(r):
        if r == 0:
            return 1
        digits = [(r>>(4*j))%16 for j in range(9)]
        j = min((i for i in range(9) if digits[i]),key=lambda i:(digits[i],len(candidates[i])))
        value = sum(c*coefficient(r-w) for w,c in candidates[j] if ((r|GUARD)-w)&GUARD==GUARD)
        result, remainder = divmod(value,2*digits[j])
        assert remainder==0
        return result
    return coefficient(5*ONES)

if __name__ == '__main__':
    for n in range(13,19):
        observed = count(n)
        expect = 416*n**4-6704*n**3+42495*n**2-127724*n+155688
        print(n,observed,flush=True)
        assert observed==expect
