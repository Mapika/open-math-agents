"""Rigorous root count on |z|=5/6 for the circular Carlitz generating function."""
from fractions import Fraction as F

R = F(5, 6)
J = 36
H = 4096
B = 2**48


def sample(a, b, c):
    """z=(a+ib)/c exactly; return an integer pair approximating B*D_J(z)."""
    x, y = B, 0
    re, im = B, 0
    for _ in range(J):
        x, y = (x*a-y*b)//c, (x*b+y*a)//c
        den = (B+x)**2+y*y
        re -= B*(x*(B+x)+y*y)//den
        im -= B*B*y//den
    return re, im


def run():
    lower = F(1, 16)
    tail = R**(J+1) / ((1-R)*(1-R**(J+1)))
    derivative = sum(j*R**(j-1)/(1-R**j)**2 for j in range(1,J+1))
    power_error = 2/(B*(1-R))
    value_error = J*(power_error/((1-R)*(1-R-power_error))+F(2,B))
    displacement = 2*R*derivative/H
    assert tail + displacement + value_error < lower
    # The minor polygon endpoint error is paid twice when comparing endpoints.
    assert displacement + 2*value_error < lower
    assert sum(R**(3*j)/(1+R**(3*j)) for j in range(1,26)) > 1
    assert R**4 < F(1,2)
    vertices = []
    for q in range(4):
        for k in range(H):
            a, b, c = 5*(H*H-k*k), 10*k*H, 6*(H*H+k*k)
            for _ in range(q):
                a, b = -b, a
            x,y = sample(a,b,c)
            assert x != 0 and 256*(x*x+y*y) > B*B
            vertices.append((x,y))
    winding = 0
    for (a,b),(c,d) in zip(vertices,vertices[1:]+vertices[:1]):
        if (a>0) == (c>0):
            continue
        # Height on the vertical axis is (a*d-b*c)/(a-c).
        det = a*d-b*c
        assert det != 0
        if det*(a-c)>0:
            winding += 1 if a>0 else -1
    assert winding == 1
    print(f'{len(vertices)} vertices; radius {R}; winding {winding}')
    print(f'Analytic error bounds: tail {float(tail):.8f}, '
          f'mesh {float(displacement):.8f}, rounding {float(value_error):.2e}')


if __name__ == '__main__':
    run()
