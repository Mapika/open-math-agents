"""Check the polynomial identity against the original max-ceiling definition."""
from math import comb
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c
def trim(a):
    while a and a[-1]==0: a.pop()
    return a
def triangular(n): return n*(n+1)//2
def L(n):
    if n==1: return 1
    return max(-(-triangular(triangular(n)-triangular(n-m))//m)
               for m in range(2,n+1))
# Numerator after multiplying all twelve rational series by (1-x^12)^4.
num=[0]*49
for r in range(1,13):
    row=[L(12*k+r) for k in range(4)]
    for j in range(4):
        for d in range(4-j):
            num[r+12*(j+d)]+=row[0]*comb(3-j,d)*(-1)**d
        row=[y-x for x,y in zip(row,row[1:])]
den=[1]
for p in [[1,-1]]*4+[[1,-1,1],[1,0,1],[1,1,1],[1,1,1],[1,0,-1,0,1]]:
    den=mul(den,p)
p=[0,1,0,3,-2,6,-5,9,-7,10,-7,9,-5,5,-3,3,-1]
tower=[0]*49
for j in range(5): tower[12*j]=comb(4,j)*(-1)**j
assert trim(mul(den,num))==trim(mul(p,tower))
print("Exact polynomial identity holds")
