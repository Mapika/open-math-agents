"""Construct optimal open paths of alternating unit steps on rectangular boards."""

def path(w, h):
    if min(w, h) == 1:
        return [(0, 0)] + ([(1, 0)] if w > 1 else [(0, 1)] if h > 1 else [])
    if (w % 2 and not h % 2) or (w % 2 == h % 2 == 0 and w > h):
        return [(y, x) for x, y in path(h, w)]
    if h % 2 == 0:
        if w == 2:
            return [(x, y) for y in range(h) for x in (y % 2, 1-y % 2)]
        cells = [(x, y) for y in range(h) for x in
                 ((y % 2, 1-y % 2) if y < h-1 else (y % 2,))]
        for x in range(2, w):
            y = h-1-x%2
            cells.append((x,y))
            if x < w-1:
                cells.append((x, 2*h-3-y))
        return cells + [(w-1-x, h-3-y) for x,y in path(w-2,h-2)]
    if w % 2 == 0:
        cells = [(1, 0)]
        for panel in range(w//2):
            x = 2*panel
            for i in range(h):
                y = i if panel%2 == 0 else h-1-i
                if i == 0:
                    cells.append((x, y))
                else:
                    cells.append((x+(i-1)%2, y))
                    if i < h-1 or panel == w//2-1:
                        cells.append((x+i%2, y))
        return cells
    cells = [(0,1),(0,0),(1,0),(1,1)]
    for j in range(h//2):
        e = 1-2*(j%2)
        x,y = cells[-1]
        for _ in range(w//2-1):
            cells.extend([(x+e,y),(x+e,y-1),(x+2*e,y-1),(x+2*e,y)])
            x += 2*e
        cells.extend([(x+e,y),(x+e,y+1),(x,y+1)])
        if j < h//2-1:
            cells.append((x,y+2))
    return cells

def optimum(w,h):
    if min(w,h) == 1:
        return min(2,w*h)
    if w%2 == h%2 == 0:
        return w*h-min(w,h)+2
    if w%2 == h%2 == 1:
        return (w-1)*(h-1)+3
    even = h if w%2 else w
    return w*h-even+2

if __name__ == '__main__':
    for w in range(1, 55):
        for h in range(1, 55):
            p = path(w,h)
            assert len(p)==len(set(p))==optimum(w,h), (w,h,len(p),optimum(w,h))
            assert all(0<=x<w and 0<=y<h for x,y in p)
            steps = [(abs(x-X),abs(y-Y)) for (x,y),(X,Y) in zip(p,p[1:])]
            assert all(x+y==1 for x,y in steps)
            assert all(a!=b for a,b in zip(steps,steps[1:]))
    print('Verified all constructed paths on all rectangles through 54 by 54.')
