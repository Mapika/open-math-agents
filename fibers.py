"""Check the moment-plane decomposition of OEIS A110128 over Q(x,w,m,b)."""
from sympy import QQ
from sympy.polys.fields import field


def check():
    K, x, w, m, b = field('x,w,m,b', QQ)
    p = 1/w**2
    a, c = m-x-1, -x*m
    roots = [1/w, -1/w]
    lines = [r*r+(x+1)*r + m*(x/r-r) for r in roots]
    parabola = -p + x*m*(m-x-1)*w**2 + x*x*m*m*w**4
    graphs = [*lines, parabola]
    marks = [(x+1+2*r)/(1+x*w*w) for r in roots]
    S = (1+x*w*w)*m-x-1
    assert S*S-4*p == (1+x*w*w)**2*(m-marks[0])*(m-marks[1])
    for r, mark in zip(roots, marks):
        assert 2*r*r+(x+1)*r-m*(r+x/r) == -(r+x/r)*(m-mark)

    terms = [K.one, m, a*m+b+x]
    for _ in range(3, 7):
        terms.append(a*terms[-1] + b*terms[-2] + c*terms[-3])
    d1 = [1, -a*a-2*b, b*b-2*a*c, -c*c]
    d2 = [1, b, a*c, -c*c]
    d = [sum(d1[k]*d2[i-k] for k in range(max(0, i-3), min(i, 3)+1))
         for i in range(7)]
    denominator = sum(w**(2*i)*coeff for i, coeff in enumerate(d))
    for e in [0, 1]:
        residues = [-r**e*(r+x)**2*(r+1)**2/(2*(2*r*r+(x+1)*r-m*(r+x/r)))
                    for r in roots]
        residues.append(-(2 if e == 0 else S)*(p+x*S+x*x)*(p+S+1)/(S*S-4*p))
        decomp = sum(residue/(b-g) for residue, g in zip(residues, graphs))
        numerator = sum(w**(2*i)*sum(d[k]*terms[i-k+e]*terms[i-k] for k in range(i+1))
                        for i in range(6))
        assert decomp == numerator/denominator

    # Each edge has two marked points and four graph intersections, all rational.
    edges = [(x-1)*m-x, -(x-1)*m-x]
    intersections = [
        [[r*(r+1)/(r-1)] for r in roots] + [[p, p*(x-p)/(x*(p+x))]],
        [[r*(r+x)/(r-x)] for r in roots] + [[p/x, p*(x-p)/(p+x)]],
    ]
    for edge, table in zip(edges, intersections):
        for g, points in zip(graphs, table):
            leading = (g-edge).diff(m)
            if len(points) == 2:
                leading = leading.diff(m)/2
            factorization = leading
            for point in points:
                factorization *= m-point
            assert factorization == g-edge


if __name__ == '__main__':
    check()
    print('Both partial fractions and all six graph-edge factorizations verified symbolically.')
