"""Check the height and elliptic-log inequalities for OEIS A245621.

Run with Python 3 and python-flint 0.8.0. All interval tests use Arb balls.
The lattice's change of basis and its length bounds use exact integers.
"""
from fractions import Fraction
from flint import acb, arb, ctx, fmpz_mat


def height_interval(x):
    """Enclose twice the canonical height from five exact doublings."""
    x = Fraction(x)
    for _ in range(5):
        x = (x**4 - 2376*x) / (4*x**3 + 1188)
    height = arb(max(abs(x.numerator), x.denominator)).log() / 4**5
    return height + arb(0, 8) / 4**5


def real_rf(x, y, z):
    enclosure = acb.elliptic_rf(x, y, z)
    assert enclosure.is_finite() and enclosure.imag.contains(0)
    return enclosure.real


def check():
    ctx.dps = 80
    h1, h2, hsum = (height_interval(x) for x in (-6, 12, -2))
    cross = (hsum - h1 - h2) / 2
    assert h1 > arb('0.50') and h2 > arb('0.90') and abs(cross) < arb('0.27')
    assert arb(18)**10206 * arb(9)**1944 < arb(10)**14667

    check_lattice(40_000, 8888)
    check_lattice(24, 4)
    print("Verified the height bounds and both elliptic-log lattice certificates.")


def check_lattice(digits, min_length_exponent):
    ctx.dps = digits + 50
    scale = 10**digits
    rho = arb(297).root(3)
    e = -rho
    c = acb(rho / 2, rho * arb(3).sqrt() / 2)
    period = 2 * real_rf(0, acb(e) - c, acb(e) - c.conjugate())
    assert period > 1

    floors = []
    for x in (arb(-6), arb(12), -24 / arb(49).root(3)):
        z = acb(x)
        angle = real_rf(z - e, z - c, z - c.conjugate()) / period
        rounded = (angle * scale).floor().unique_fmpz()
        assert rounded is not None
        floors.append(rounded)

    lattice = fmpz_mat([
        [1, 0, 0, floors[0]],
        [0, 1, 0, floors[1]],
        [0, 0, 1, floors[2]],
        [0, 0, 0, scale],
    ])
    basis, transform = lattice.lll(transform=True)
    assert transform * lattice == basis and abs(transform.det()) == 1
    gram = basis * basis.transpose()
    previous = 1
    for k in range(1, 5):
        minor = fmpz_mat([[gram[i, j] for j in range(k)] for i in range(k)]).det()
        assert minor > previous * 10**(2*min_length_exponent)
        previous = minor


if __name__ == "__main__":
    check()
