from sympy import Poly, symbols, ZZ
s = symbols('s')
P=lambda e:Poly(e,s,domain=ZZ)
for lower in [9,20,2849]:
 a=P(s+lower)
 u=[a,a*a-a+1]
 for n in range(2,24):
    p,q=u[-2:]; nxt,r=divmod(q*q,p)
    if r.LC()<0:r+=p;nxt-=1
    if not all(min(h.all_coeffs())>=0 and h.eval(0)>0 for h in [p,r,p-r]):
        print('sign failure',lower,n);break
    u.append(nxt)
 else:
    h=u[23]+(1-a)*u[22]-u[21]+u[20]+u[18]+u[0]
    print(lower,h.as_expr().subs(s,s-lower).expand(),h)
