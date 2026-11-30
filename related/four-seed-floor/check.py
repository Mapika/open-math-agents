"""Finite exact checks for the spectral gap and first fixed windows."""
from fractions import Fraction

f = [4, 1, 0, -1, -1, -1, -1, -1]
w = [Fraction(1)]
for n in range(1, 17):
    w.append(-sum(f[i]*w[n-i] for i in range(1, min(n, 7)+1))/4)
assert all(0 < 4*w[n] < 1 for n in range(2, 17))
weights = []
for n in range(1, 16):
    p = -sum(Fraction(f[i],4)*w[n-i] for i in range(8) if 0 <= n-i <= 8)
    weights.append(p)
assert all(x == 0 for x in weights[:8])
assert all(x > 0 for x in weights[8:]) and sum(weights) == 1

def rem(a, b, p):
    a = a[:]
    while len(a) >= len(b):
        shift = len(a)-len(b)
        scale = a[-1]*pow(b[-1], -1, p) % p
        for i, v in enumerate(b):
            a[i+shift] = (a[i+shift]-scale*v) % p
        while a and not a[-1]:
            a.pop()
    return a

a = [z % 7 for z in [0]+f]
b = [i*a[i] % 7 for i in range(1, len(a))]
while b:
    a, b = b, rem(a, b, 7)
assert len(a) == 1
print("15 positive-window bounds, seven consecutive positive weights and squarefree polynomial verified.")
