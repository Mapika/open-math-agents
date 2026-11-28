"""Symbolically certify the limiting moments and check finite residual sums exactly."""
from fractions import Fraction

import sympy as sp


def check_symbolic():
    n, z, x = sp.symbols("n z x")
    d = 2*n + 2
    radical = sp.sqrt(2)
    order = 8

    def poly(expr):
        return sp.Poly(expr, n, extension=radical).as_expr()

    def choose(value, degree):
        return sp.prod(value-j for j in range(degree))/sp.factorial(degree)

    def centered_sum(length, power):
        if power % 2:
            return 0
        return sp.factor(sp.summation((2*x-length-1)**power, (x, 1, length)))

    first = sp.series(sp.sinh(z)/sp.sqrt(1+sp.cosh(z)**2), z, 0, order).removeO()
    second = sp.series(sp.sinh(z)*sp.cosh(z)/(1+sp.cosh(z)**2), z, 0, order).removeO()
    derivative = sp.expand((n+1)*first-second)
    cumulant = [0]+[derivative.coeff(z,j-1)*sp.factorial(j-1) for j in range(1,order+1)]
    expected = [(n+1)/radical-sp.Rational(1,2), -(n+1)*radical/4-sp.Rational(1,2),
                -11*(n+1)*radical/8+7, 491*(n+1)*radical/16-53]
    assert all(sp.expand(cumulant[2*j]-v)==0 for j,v in enumerate(expected, 1))

    limits = {2:sp.Rational(7,3)-2*radical, 4:sp.Rational(71,5)-10*radical,
              6:sp.Rational(631,7)-63*radical, 8:sp.Rational(5551,9)-1315*radical/3}
    moment, initial, averaged, powers = [1], [1], [1], [0]
    fixed = [0]+[centered_sum(d,j) for j in range(1,order+1)]
    for j in range(1,order+1):
        moment.append(poly(sum(choose(j-1,i-1)*cumulant[i]*moment[j-i] for i in range(1,j+1))))
        initial.append(poly(-sum(initial[j-i]*fixed[i] for i in range(1,j+1))/j))
        averaged.append(poly(sum(initial[i]*choose(d-i,j-i)*moment[j-i] for i in range(j+1))))
        powers.append(poly(-j*averaged[j]-sum(powers[i]*averaged[j-i] for i in range(1,j))))
        if j % 2 == 0:
            residual = sp.Poly(powers[j]-centered_sum(n+2,j), n, extension=radical)
            assert residual.degree() == j+1 and residual.LC() == limits[j]
    assert limits[6] > 1 and -limits[8] > sp.Rational(115,100)**8


def normalized_moments(n, order=8):
    previous, current = [0], [1]
    for _ in range(n):
        following = [0]*(len(current)+1)
        for i, value in enumerate(current):
            following[i] += value
            following[i+1] += value
        for i, value in enumerate(previous):
            following[i+1] += value
        previous, current = current, following

    # Remove the known factors first. The i=0 term has consecutive offsets
    # n+3,...,3n+1; increasing i replaces one outer factor by an opposite one.
    row = [1]+[0]*order
    for shift in range(n+3,3*n+3,2):
        for k in range(order,0,-1):
            row[k] += shift*row[k-1]
    numerator = [0]*(order+1)
    for i, weight in enumerate(current):
        for k in range(order+1):
            numerator[k] += weight*row[k]
        add, remove = -n-3-2*i, 3*n+1-2*i
        old = row[0]
        for k in range(1,order+1):
            original = row[k]
            row[k] += add*old-remove*row[k-1]
            old = original
    coefficients = [Fraction(x,numerator[0]) for x in numerator]
    power = [0]
    for k in range(1,order+1):
        power.append(-k*coefficients[k]-sum(coefficients[j]*power[k-j] for j in range(1,k)))
    return [value/Fraction(n*(n+1)**j) for j,value in enumerate(power)]


if __name__ == "__main__":
    check_symbolic()
    for n in (50,200,500,1200):
        row = normalized_moments(n)
        assert all(row[k] == 0 for k in (1,3,5,7))
        print(f"n={n}: sixth={float(row[6]):.7f}, eighth={float(row[8]):.7f}")
    print("The four symbolic degrees and leading coefficients agree exactly.")
