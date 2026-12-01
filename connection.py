"""Generate the two rational eleven-state connections for the final constant term.

Rows differentiate the ordered moments (B+, B-, Gaussian, seven edge poles, 1).
Run with --export file to save both matrices and the two parity rows as fractions.
"""
import argparse
import json
from pathlib import Path

from sympy import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring

K, q, s = field('q,s', QQ)
R, m = ring('m', K.to_domain())
x, w = q*q, s/q
p = 1/w**2
rs = [1/w, -1/w]
gs = [r*r+(x+1)*r + m*(x/r-r) for r in rs]
gs.append(-p+x*m*(m-x-1)*w**2+x*x*m*m*w**4)
marks = [(x+1+2*r)/(1+x*w*w) for r in rs]
es = [(x-1)*m-x, -(x-1)*m-x]
points = [
    [[r*(r+1)/(r-1)] for r in rs] + [[p, p*(x-p)/(x*(p+x))]],
    [[r*(r+x)/(r-x)] for r in rs] + [[p/x, p*(x-p)/(p+x)]],
]
ts = [((x+1)*m+x+g)/(2*x) for g in gs]
edge_parameters = []
for k in range(2):
    for group in points[k]:
        for point in group:
            parameter = point / (1 if k == 0 else x)
            if parameter not in edge_parameters:
                edge_parameters.append(parameter)
assert len(edge_parameters) == 7


def zero_row():
    return [K.zero for _ in range(11)]


def ev(poly, y):
    return poly(y) if y else poly.get((0,), K.zero)


def derivative(poly, variable):
    return R.from_dict({key: value.diff(variable) for key, value in poly.items()})


def reduce_poly(poly, twist):
    """Write poly = certificate' - twist * certificate + remainder."""
    work = poly.copy()
    certificate = R.zero
    while work and work.degree() >= twist.degree():
        term = -work.LC/twist.LC * m**(work.degree()-twist.degree())
        work -= term.diff(m) - twist*term
        certificate += term
    assert work.degree() <= 0
    return certificate, work.get((0,), K.zero)


def boundary(row, j, numerator, simple, point, dotg, dx, dc, multiplier):
    """Restrict the m,b primitives to each edge and extract their simple poles.

    f is 1 if simple is false, else 1/(m-point).
    C = numerator + dc*f is the m-transport primitive.
    """
    g = gs[j]
    for k, (edge, scale) in enumerate(zip(es,[K.one,x])):
        am = -1/(2*x) if k == 0 else -K.one/2
        ab = 1/(2*x*(x-1)) if k == 0 else -1/(2*(x-1))

        def frame(y):
            # u=0 along the first boundary, u=m/x along the second.
            u = K.zero if k == 0 else y/x
            return dx*u, dx*(y-1+(1-3*x)*u)

        def data(y):
            f = 1/(y-point) if simple else K.one
            C = ev(numerator,y)+dc*f
            U,V = frame(y)
            return (am*(U*f+C)+ab*((V-ev(dotg,y))*f+ev(g.diff(m),y)*C),
                    -ab*dx/x*f)

        v0, plain = data(K.zero)
        at0 = v0/(ev(edge,0)-ev(g,0))+plain
        residue_sum_at0 = K.zero
        for y in points[k][j]:
            idx = edge_parameters.index(y/scale)
            val = data(y)[0]/(scale*(edge.diff(m)(y)-g.diff(m)(y)))
            row[3+idx] += multiplier*val
            residue_sum_at0 -= val/(y/scale)
        # Across both graphs, the artificial pole at point cancels. In that
        # combined expression the polynomial part is bounded at infinity.
        row[-1] += multiplier*(at0-residue_sum_at0)


def connection(variable):
    dx = x.diff(variable)
    ell = -dx*(1/x+1/(x-1))
    result = []
    for state in range(3):
        row = zero_row()
        simple = state < 2
        gamma = marks[state] if simple else K.zero
        dgamma = gamma.diff(variable)
        for j, sign in ([(state,1),(2,-1)] if simple else [(2,1)]):
            t = ts[j]
            dt = derivative(t,variable)
            tg = t.diff(m)
            h = R(ell)-dt-tg*dgamma
            if simple:
                a = h(gamma)
                if j == state:
                    row[state] = a
                else:
                    assert row[state] == a
                h = (h-a).exquo(m-gamma)
            C,c = reduce_poly(h,tg)
            row[2] += sign*c
            boundary(row,j,C,simple,gamma,derivative(gs[j],variable),dx,-dgamma,sign)
        result.append(row)
    for i,d in enumerate(edge_parameters):
        row = zero_row()
        row[3+i] = -d.diff(variable)
        row[-1] = -d.diff(variable)/d
        result.append(row)
    result.append(zero_row())
    return result


def parity(e):
    row = zero_row()
    S = (1+x*w*w)*m-x-1
    # Polynomial part of the parabola residue, after discarding its two
    # simple poles. Their residues cancel the two line residues.
    den = S*S-4*p
    num = -(2 if e == 0 else S)*(p+x*S+x*x)*(p+S+1)
    poly,rem = divmod(num,den)
    for i,(r,y) in enumerate(zip(rs,marks)):
        row[i] = r**e*(r+x)**2*(r+1)**2/(2*(r+x/r))
        assert rem(y) == -den.diff(m)(y)*row[i]
    C,c = reduce_poly(poly,ts[2].diff(m))
    row[2] = c
    # Only the polynomial m-transport primitive is needed.
    for k,(edge,scale) in enumerate(zip(es,[K.one,x])):
        am = -1/(2*x) if k == 0 else -K.one/2
        ab = 1/(2*x*(x-1)) if k == 0 else -1/(2*(x-1))
        numer = (am+ab*gs[2].diff(m))*C
        # proper, with two distinct simple poles
        assert numer.degree() < (edge-gs[2]).degree()
        for y in points[k][2]:
            row[3+edge_parameters.index(y/scale)] += numer(y)/(scale*(edge.diff(m)(y)-gs[2].diff(m)(y)))
    return row


def verify(flat, parity_rows):
    dq,ds = flat
    for i in range(11):
        for j in range(11):
            residual = dq[i][j].diff(s)-ds[i][j].diff(q)
            residual += sum(dq[i][k]*ds[k][j]-ds[i][k]*dq[k][j] for k in range(11))
            assert not residual, (i,j)
    assert all(row[0] and row[1] for row in parity_rows)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export',type=Path)
    args = parser.parse_args()
    matrices = [connection(v) for v in (q,s)]
    inputs = [parity(e) for e in range(2)]
    verify(matrices,inputs)
    if args.export:
        args.export.write_text(json.dumps({key:[[str(v) for v in row] for row in mat]
                                           for key,mat in zip(['dq','ds','inputs'],[*matrices,inputs])},
                                          indent=1)+'\n')
    print('Both eleven-by-eleven connection matrices commute under mixed differentiation.')
