"""Finite integer-polynomial certificate for the degree-seven floor family."""
from math import comb

def add(*polys):
    return [sum(p[j] for p in polys if j < len(p)) for j in range(max(map(len, polys)))]

def scale(c, p):
    return [c * v for v in p]

def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out

def positive_on_quarter(p):
    # Replacing y by z/(4(1+z)) and clearing the positive denominator.
    degree = len(p) - 1
    coeff = [sum(p[i] * 4**(degree-i) * comb(degree-i, j-i)
                 for i in range(j+1)) for j in range(degree+1)]
    assert min(coeff) >= 0 and max(coeff) > 0

def positive_on_nonnegative(p):
    assert min(p) >= 0 and p[0] > 0

one = [1]
r = [one, [0,1,0,-1,-1,-1,-1], [0,0,-1,-1,-1,-1],
     [0,-1,-1,-1,-1], [0,-1,-1,-1], [0,-1,-1], [0,-1]]
w = [one]
for n in range(1,21):
    w.append(scale(-1,add(*(mul(r[j], w[n-j]) for j in range(1,min(6,n)+1)))))
for n in range(2,15):
    positive_on_quarter(w[n])
    positive_on_quarter(add(one, scale(-2,w[n])))
positive_on_quarter(add(one,w[1]))
for n in range(5,18):
    assert w[n+2][0] == 0
    d = add(w[n+2][1:], scale(-1,w[n+3]))
    positive_on_quarter(d)
    positive_on_quarter(add([7],scale(-8,d)))

# Direct first five floor windows, over all integer a=t+4 with t>=0.
a = [4,1]
h = [one]
for n in range(1,8):
    nxt = mul(a,h[-1])
    if n >= 2:
        nxt = add(nxt,h[n-2])
    for j in (4,5,6,7):
        if j <= n:
            nxt = add(nxt,scale(-1,h[n-j]))
    h.append(nxt)
for n in range(5):
    u,v,z = h[n+1:n+4]
    rem = add(mul(v,v), scale(-1,mul(u,z)))
    positive_on_nonnegative(rem)
    positive_on_nonnegative(add(u,scale(-1,rem)))
print("All finite polynomial inequalities verified.")
