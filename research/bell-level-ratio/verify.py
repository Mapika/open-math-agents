"""Rigorous rational certificate for the numerical A261280 constant (Python 3)."""

from fractions import Fraction as Q
from math import prod


def multiply(u, v, degree):
    return [sum(u[i] * v[k-i] for i in range(max(0, k+1-len(v)), min(k+1, len(u))))
            for k in range(degree+1)]


def multiplier(degree):
    # Q(t) = log(1+2t)/(2t). We need one extra coefficient for division by t.
    q = [Q((-2)**i, i+1) for i in range(degree+2)]
    inv = [Q(1)]
    for n in range(1, degree+2):
        inv.append(-sum(q[i]*inv[n-i] for i in range(1, n+1)))
    logq = [Q(0)] + [
        sum(i*q[i]*inv[n-i] for i in range(1, n+1))/n for n in range(1, degree+1)
    ]
    eps = [inv[n+1] - int(n == 0) - logq[n]/3 for n in range(degree+1)]
    assert eps[:3] == [0, 0, Q(1, 18)]
    exp_eps = [Q(1)]
    for n in range(1, degree+1):
        exp_eps.append(sum(i*eps[i]*exp_eps[n-i] for i in range(1, n+1))/n)
    return exp_eps, [Q(0)] + q[:degree]


def compute_polynomial(m):
    degree = m+1
    e, p = multiplier(degree)
    column = e.copy()
    defect = e.copy()
    defect[0] -= 1
    a = [Q(1)]
    for j in range(1, m+1):
        column = multiply(column, p, degree)
        assert column[j] == 1 and column[j+1] == -j
        coefficient = defect[j+1]/j
        a.append(coefficient)
        for i in range(j, degree+1):
            defect[i] += coefficient*(column[i] - int(i == j))
    assert all(x == 0 for x in defect)
    # Independently check the truncated functional equation by Horner evaluation.
    composed = [Q(0)] * (degree+1)
    for coefficient in reversed(a):
        composed = multiply(composed, p, degree)
        composed[0] += coefficient
    assert multiply(e, composed, degree) == a + [Q(0)]
    return a


def exp_bounds(x):
    # Exact enclosure of exp(x/1024), rounded to rational grid before powering.
    y = x/1024
    assert 0 < y < 1
    term = total = Q(1)
    for k in range(1, 40):
        term *= y/k
        total += term
    upper = total + 2*term*y/40
    grid = 10**32
    return (Q((total*grid).__floor__(), grid)**1024,
            Q((upper*grid).__ceil__(), grid)**1024)


def check():
    m, R = 36, 37
    a = compute_polynomial(m)
    assert sum(abs(aj)*Q(4, 15)**j for j, aj in enumerate(a)) < 2
    assert 100 * (Q(1,R**2) + Q(2,R)) < 6
    # 3^R bounds exp(R); 3^6 bounds the total multiplier along an orbit;
    # 9 bounds e*sqrt(2*pi); 114 bounds the Schwarz norm of the defect.
    error = 9*3**(R+6)*114*(1+Q(2*R,m+1))*Q(5,R)**(m+2)
    assert error < Q(1, 10**9)

    b = Q(5,3)
    t = sum(aj / prod(b+i for i in range(j)) for j, aj in enumerate(a))
    shift = 100
    x = b + shift
    s = t*prod(b+i for i in range(shift))
    assert s > 0 and (3-6*x).denominator == 1
    pre = s**6 * x**int(3-6*x)
    rhi = 1/(12*x)
    rlo = rhi - 1/(360*x**3)
    lo = pre * exp_bounds(6*(x+1-rhi))[0]
    hi = pre * exp_bounds(6*(x+1-rlo))[1]
    assert Q("7.78898631")**6 < lo <= hi < Q("7.78898649")**6
    assert error < Q("0.00000001")
    print("7.7889863 < c < 7.7889865")


if __name__ == '__main__':
    check()
