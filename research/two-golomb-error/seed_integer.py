"""Independent all-integer finite-band audit for A088519. Requires python-flint."""
from bisect import bisect_left
from fractions import Fraction as Q
from math import isqrt
from flint import fmpz
# a(i) = 1 + number of earlier right endpoints strictly below i.
# Summing the associated step functions twice gives triangular polynomials.
def triang(x): return x*(x+1)//2
E=[0]; S=[0]; T=[0]
def polynomial(n,j):
    return ((j+1)*(n*n+n)-(2*n+1)*S[j]+T[j])//2
def B(n):
    return polynomial(n,bisect_left(E,n,1)-1)
for j in range(1,100001):
    t=B(j)
    E.append(t);S.append(S[-1]+t);T.append(T[-1]+t*t)
edge_images=[B(e) for e in E]
# Solve the quadratic explicitly on the correct nested block.
def value(n):
    j=bisect_left(edge_images,n,1)-1
    a=j+1
    b=a-2*S[j];c=T[j]-S[j]-2*n
    k=(isqrt(b*b-4*a*c)-b)//(2*a)
    k+=polynomial(k,j)<n
    assert E[j]<k<=E[j+1] and B(k-1)<n<=B(k)
    return k
# OEIS b088519.txt, read November 29, 2026. Three entries conflict with its defining rule.
published=(1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10)
assert [n for n,v in enumerate(published,1) if value(n)!=v] == [56,75,97]
lo=2**54;hi=2**90
# Exact rational upper bounds r < 577/1393, 1/D < 577/1970, C < 1.43284.
lower,upper=Q(408,985),Q(577,1393)
assert (1+lower)**2<2<(1+upper)**2
assert (1-lower)/2==Q(577,1970)
Cup=Q(143284,100000)
assert (3+upper)**577<Cup**1970
# Strengthen the claimed 1.0001 by a margin. All following tests are pure integer comparisons.
fac=Cup*Q(100012,100000)
den=fmpz(fac.denominator)**1393; num=fmpz(fac.numerator)**1393
start=lo;count=0
while start<=hi:
    finish=min(hi,start+start//10000)
    v=value(start)
    assert den*fmpz(v)**1393>num*fmpz(finish)**577
    start=finish+1;count+=1
print('three published discrepancies checked: 56, 75, 97; tested positions',lo,hi,'runs',value(lo),value(hi),'integer certificates',count,'relative band margin 0.00012',flush=True)
