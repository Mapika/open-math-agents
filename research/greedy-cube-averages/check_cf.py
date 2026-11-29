"""Check the integral cube obstruction by exact continued-fraction intervals."""
import sys

def integer_cuberoot(n):
    x = 1 << ((n.bit_length()+2)//3)
    while True:
        y = (2*x + n//(x*x))//3
        if y >= x:
            assert x**3 <= n < (x+1)**3
            return x
        x = y

def check(digits):
    bound = 2 * 10**digits
    scale = 10**(2*digits+16)
    lo = integer_cuberoot(49*scale**3)
    a,b,c,d = lo,scale,lo+1,scale
    h0,h1,k0,k1 = 0,1,1,0
    tested = 0
    coefficients = 0
    sieve = 7*11*13*17*19*23
    while k1 <= bound:
        x,r = divmod(a,b)
        y,s = divmod(c,d)
        assert x == y and r and s
        for v in sorted({1,x-1,x}):
            if not 1 <= v <= x:
                continue
            h,k = v*h1+h0,v*k1+k0
            if k == 0 or k > bound or h < 4 or h%7 != 4:
                continue
            tested += 1
            z,w=h%sieve,k%sieve
            if (z**3+8*z+2-49*w**3)%sieve:
                continue
            assert h**3+8*h+2 != 49*k**3, ("counterexample",(h+3)//7,k)
        h0,h1,k0,k1 = h1,x*h1+h0,k1,x*k1+k0
        a,b,c,d = b,r,d,s
        coefficients += 1
    return coefficients, tested

if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        print(n,*check(n),flush=True)
