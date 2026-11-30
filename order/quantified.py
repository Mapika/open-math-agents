"""Exact Newton degree and sign data for the polynomial-size agreement bound."""
from pathlib import Path
import runpy
tools = runpy.run_path(str(Path(__file__).with_name('certificate.py')))
X, E, Poly = (tools[k] for k in ('X', 'E', 'Poly'))
limit = 8
Q = Poly([1])
for _ in range(limit+1):
    v = tools['reciprocal'](Q, limit)
    Q = (1 + X**2*v - sum((X**(e+1)*v**e for e in E),Poly())).truncate(limit+1)
layer = tools['leading_layer']
layer.__globals__['Q'] = Q
for r in range(18):
    best = None
    supports = []
    for h in range(limit+1):
        degree = max(0,(18*h+1-r)//14)
        values = [layer(5+i,r,h) for i in range(degree+1)]
        newton = []
        while values:
            newton.append(values[0])
            values = [b-a for a,b in zip(values,values[1:])]
        while newton and not newton[-1]:
            newton.pop()
        if not newton:
            continue
        score = 14*(len(newton)-1) - 18*h
        if best is None or score > best:
            assert newton[-1] > 0
            supports.append(h)
            best = score
    assert best == (r%2)-r
    print('residue',r,'successive positive supports',supports,'final weight',best)
