"""Certified endpoints for the strict shifted-harmonic block construction."""
from fractions import Fraction

def block_sign(u, v, z):
    """Sign of H_z - 2 H_v + H_u at a proposed endpoint z >= v."""
    assert 1 <= u < v <= z
    num = (2*z+1)*(2*u+1)
    den = (2*v+1)**2
    if abs(num-den)*u**2 > 4*max(num,den):
        return 1 if num > den else -1
    if z > 100000:
        raise ArithmeticError("Centered-log bound inconclusive; add precision")
    difference = sum((Fraction(1,i) for i in range(v+1,z+1)), Fraction()) - sum((Fraction(1,i) for i in range(u+1,v+1)), Fraction())
    return (difference > 0) - (difference < 0)

def endpoints(shift, precision):
    u = shift + 1
    v = u
    total = Fraction()
    while total <= 1:
        v += 1
        total += Fraction(1, v)
    count = 2
    while u.bit_length() < precision + 5:
        z = ((2*v+1)**2 - (2*u+1))//(2*(2*u+1)) + 1
        while block_sign(u,v,z) <= 0:
            z += 1
        while block_sign(u,v,z-1) > 0:
            z -= 1
        u,v = v,z
        count += 1
    return count,u,v

def powers(shift, dimension, bits):
    """Floors of 2^bits times lambda^j, certified by outward rounding."""
    extra = 3*dimension+24
    scale = 1 << (bits+extra)
    count,u,v = endpoints(shift,bits+extra+12)
    low,high = (v+1)*scale//(u+1), ((v+2)*scale+u-1)//u
    assert low>2*scale and high<4*scale
    lo=hi=scale
    result=[]
    for j in range(dimension):
        assert (lo>>extra)==(hi>>extra)
        result.append(lo>>extra)
        lo,hi=lo*low//scale,(hi*high+scale-1)//scale
    return count,result

def initial_terms(shift, count):
    """Original a(1),...,a(count), with strict endpoint comparisons."""
    u, v = shift+1, shift+1
    total=Fraction()
    while total<=1:
        v+=1
        total+=Fraction(1,v)
    values=[u-shift,v-shift]
    while len(values)<count:
        z=((2*v+1)**2-(2*u+1))//(2*(2*u+1))+1
        while block_sign(u,v,z)<=0:
            z+=1
        while block_sign(u,v,z-1)>0:
            z-=1
        u,v=v,z
        values.append(v-shift)
    return values[:count]
