"""Exact formal-series certificate for A086853. Requires SymPy."""
from sympy import symbols, cancel, diff, expand
x,t,z,n=symbols('x t z n')
polys=[-514*n+2465,2*(257*n**2-955*n-1085),-555*n**2+2483*n-1670,
       16*(-17*n**2+73*n-75),354*n**2+528*n-2299,
       2*(-121*n**2+1045*n-1401),3*(67*n-115)*(n-4)]
u=x*(1+(t-1)*x)/(1-(t-1)*x)
y=u.subs(t,0); y1=diff(u,t).subs(t,0); y2=diff(u,t,2).subs(t,0)/2
def derivative(pair, v, arg):
    c,e=pair
    return (cancel(diff(c,v)-e*diff(arg,v)/arg**2),
            cancel(diff(e,v)+e*(1-arg)*diff(arg,v)/arg**2))
D=derivative((0,1),z,z)
DD=derivative(D,z,z)
A=tuple(cancel(y2*d.subs(z,y)+y1**2*dd.subs(z,y)/2) for d,dd in zip(D,DD))
def theta(pair):
    return tuple(cancel(x*p) for p in derivative(pair,x,y))
B=theta(A);C=theta(B)
res=[]
for k in (0,1):
    s=0
    for j,P in enumerate(polys):
        shifted=expand(P.subs(n,n+j))
        s+=x**j*(shifted.coeff(n,0)*A[k]+shifted.coeff(n,1)*B[k]+shifted.coeff(n,2)*C[k])
    res.append(cancel(s))
print('A =',A[0].factor(),'+',A[1].factor(),'* F(y)')
print('residual',res)
assert res[1]==0
assert res[0].as_poly(x).degree()<=5
