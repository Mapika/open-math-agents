from sympy import Poly, symbols, ZZ
s = symbols('s')
P=lambda e:Poly(e,s,domain=ZZ)
a=P(s+9)
u=[a,a*a-a+1]
for n in range(2,20):
 p,q=u[-2:]; nxt,r=divmod(q*q,p)
 if r.LC()<0:r+=p;nxt-=1
 assert all(min(h.all_coeffs())>=0 and h.eval(0)>0 for h in [p,r,p-r])
 u.append(nxt)
for i in [17,18,19]:
 p,q=u[i],u[i-1]
 b=p**22*(p+(1-a)*q)-p**21*q**2+p**20*q**3+p**18*q**5+q**23
 print('index',i,'degree',b.degree(),'LC sign',b.LC()>0,'positive coeffs',sum(c>0 for c in map(int,b.all_coeffs())),'negative coeffs',sum(c<0 for c in map(int,b.all_coeffs())),'ct sign',b.eval(0)>0)
