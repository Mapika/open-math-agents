"""Exclude the Pisot alternative by Boyd's Schur coefficient test at the harmonic ratio."""
import sys
from flint import arb, fmpq, ctx
from blocks import endpoints

def exclude(shift, precision=512):
    ctx.prec = precision
    _, u, v = endpoints(shift, precision + 32)
    ratio = arb(fmpq(v+1, u+1)).union(arb(fmpq(v+2, u)))
    assert ratio > 2 and ratio < 3
    levels = [0] * 70
    def visit(previous, coefficients, numerator, denominator, radius):
        n = len(coefficients)
        assert n < len(levels)
        levels[n] += 1
        # Center of the next possible coefficient of f is [z^n] numerator/denominator.
        last = coefficients[-1] if n else 0
        middle = -sum((denominator[j]*coefficients[n-j] for j in range(1,n)), arb(0))
        # u_n = L u_(n-1) - c_(n-1) + L c_n, |c_n-middle| <= radius.
        center = ratio*(previous+middle)-last
        width = ratio*radius
        low = int((center-width).lower().ceil().unique_fmpz())
        high = int((center+width).upper().floor().unique_fmpz())
        for new in range(low, high+1):
            if n == 0 and new <= 0:
                continue  # Choose the sign making the nonzero constant term positive.
            if n == 1 and previous == 1 and new == 0:
                continue  # Schwarz equality here forces U(z) identically 1.
            value = (new-ratio*previous+last)/ratio
            g = (value-middle)/radius
            if g > 1 or g < -1:
                continue
            # A boundary enclosure must never be silently rounded away.
            assert g > -1 and g < 1, (shift, n, previous, new)
            if n:
                p = [numerator[0]] + [
                    (numerator[k] if k<n else 0)+g*denominator[n-k]
                    for k in range(1,n+1)]
                q = [denominator[0]] + [
                    (denominator[k] if k<n else 0)+g*numerator[n-k]
                    for k in range(1,n+1)]
            else:
                p, q = [g], [arb(1)]
            visit(new, coefficients+[value], p, q, radius*(1-g*g))
    visit(0, [], [], [], arb(1))
    stop=levels.index(0)
    print('shift', shift, 'first empty depth', stop, 'visited', sum(levels))
    print('node counts', levels[:stop+1])
    return stop

if __name__ == '__main__':
    for shift in map(int, sys.argv[1:] or [5,6,7]):
        exclude(shift)
