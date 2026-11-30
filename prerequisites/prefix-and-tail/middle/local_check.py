from local import *
arcs=arc_cells()
mins, maxn, maxp = 10.,0.,0.
for left,right in [('-0.003','0'),('0','.0004')]:
 for u in grid(A(left),A(right),A('.000006')):
  pos,neg=local(u,arcs)
  assert pos > A('.86')
  if left=='0':
   assert neg<A('.00048')
   maxp=max(maxp,hi(neg))
  else:
   assert neg<A('.004')
   maxn=max(maxn,hi(neg))
  mins=min(mins,lo(pos))
print('Normalized arc bounds',mins,maxn,maxp)
assert abs((1+Q*A('.0004').exp())**2*(1+A('.0004').exp()))<100
assert 5+2*A('.003').exp()+sum((e*A('.0004')).exp() for e in E)<12
assert 12*(-M*A('.00001')).exp()<A('.5') and (-M*A('.00001')).exp()/A('.3')<A('.5')
margin=6/(2*A.pi()*10100*10**8).sqrt()-400*A(-21).exp()
assert margin>0 and margin.log()-3900 > A(10**7).log()-13700000000*A('1.000605424862').log()
assert (13700000000+M+4)//D>=2000 and (69000000000+M+4)//D<=10070
