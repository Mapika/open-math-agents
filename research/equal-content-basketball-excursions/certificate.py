"""Exact residue certificate for the equal-content basketball recurrence, over Q(n)."""
from sympy import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring

K, n = field("n", QQ)
R, x = ring("x", K)
D = x*x-1
C = [
    -2*(n+1)*(n+2)*(65*n**3+593*n**2+1772*n+1740),
    2015*n**5+24428*n**4+114387*n**3+258294*n**2+281088*n+118368,
    -4*(910*n**5+11032*n**4+52047*n**3+119686*n**2+134365*n+58980),
    3*(3*n+8)*(3*n+10)*(65*n**3+398*n**2+781*n+496),
]

def legendre_pair(i):
    """P_(n+i) = A_i P_n + B_i P_(n-1)."""
    previous = (R.zero, R.one)
    current = (R.one, R.zero)
    for s in range(i):
        previous, current = current, tuple(
            ((2*(n+s)+1)*x*a-(n+s)*b).quo_ground(n+s+1)
            for a,b in zip(current,previous))
    return current

def integrand():
    target = [R.zero,R.zero]
    ratio = K.one
    for i,c in enumerate(C):
        for j,h in enumerate(legendre_pair(i)):
            target[j] += (c*ratio)*x**(3*i)*D**(3-i)*h
        ratio *= 4*(n+i+1)*(n+i+2)**2/((3*(n+i)+2)*(3*(n+i)+3)*(3*(n+i)+4))
    return target

def derivative(A,B):
    J = (3*n+2)*D-x*(x-1)-2*(n+3)*x**2
    return (x*D*A.diff(x)+J*A+n*x*(x*A+B),
            x*D*B.diff(x)+J*B-n*x*(A+x*B))

def certify():
    target = integrand()
    A = B = R.zero
    for j in range(11):
        dA,dB = derivative(A,B)
        den = -(3*n+2+j)
        A += ((target[0]-dA).get((j,),K.zero)/den)*x**j
        B += ((target[1]-dB).get((j,),K.zero)/den)*x**j
    assert derivative(A,B) == tuple(target)
    print("Exact polynomial identity over Q(n); degrees",A.degree(),B.degree())
    return A,B

if __name__ == "__main__":
    certify()
