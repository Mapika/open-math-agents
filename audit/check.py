"""Independent exact check using polynomial division for T and formal convolution for G."""
from sympy import Poly, symbols, ZZ

s = symbols('s')
P = lambda expr: Poly(expr, s, domain=ZZ)
a = P(s+9)
f = {0:a, 1:P(1), 2:P(-1), 4:P(-1), 22:P(-1)}
d = {0:P(1), 1:P(1)-a, 2:P(-1), 3:P(1), 5:P(1), 23:P(1)}
series = []
for i in range(19):
    c = f.get(i,P(0)) - sum((v*series[i-j] for j,v in d.items() if 1<=j<=i),P(0))
    series.append(c)

def check_positive(p):
    assert p.eval(0)>0 and min(p.all_coeffs()) >= 0

literal = [a,a*a-a+1]
for i in range(2,19):
    u,v = literal[-2:]
    q,r = divmod(v*v,u)
    if r.LC()<0:
        q-=1
        r+=u
    check_positive(u)
    check_positive(r)
    check_positive(u-r)
    literal.append(q)
    print(i, 'candidate - literal:', (series[i]-q).as_expr(), 'literal remainder:', r.as_expr(), 'at a=9:', r.eval(0), '/', u.eval(0))
assert series[:18] == literal[:18] and series[18]-literal[18]==P(1)

for param in [8,9,10,2848,2849,2850,10**20]:
    u=[param,param**2-param+1]
    for i in range(2,19): u.append(u[-1]**2//u[-2])
    mismatch=[i for i in range(19) if u[i]!=series[i].eval(param-9)]
    print(param,'mismatch indices',mismatch,'floor at 18',u[18],'candidate excess',series[18].eval(param-9)-u[18])
