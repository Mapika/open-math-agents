from endpoint import endpoints, F
from math import ceil, floor

def product_bounds(x,y):
    values=[t*u for t in x for u in y]
    return min(values),max(values)

for shift in (5,6,7):
    u,v,raw=endpoints(shift,160)
    a,b=F(v+1,u+1),F(v+2,u)
    assert F(27,10)<a<b<3
    last={i+1:F(2*x+1,2) for i,x in enumerate(raw[:18])}
    def delta_bounds(i):
        vertex=last[i+1]/last[i]
        def quadratic(lam):
            return last[i+2]-2*lam*last[i+1]+lam**2*last[i]
        values=[quadratic(a),quadratic(b)]
        if a<vertex<b:values.append(quadratic(vertex))
        return min(values),max(values)
    constraints=[]
    def insert(i):
        lo,hi=delta_bounds(i)
        if i>0:assert -F(1,4)<=lo<=hi<=F(5,4)
        constraints.append(product_bounds((lo-1,hi),(a**i,b**i)))
    for i in range(1,17):insert(i)
    assert last[16]>1001
    rows=[]
    for i in (0,-1,-2):
        y=(max(k[0] for k in constraints),min(k[1] for k in constraints))
        assert y[0]<=y[1]
        yl,yu=product_bounds(y,(a**(-i),b**(-i)))
        z1=last[i+1];z2=last[i+2]
        low,high=product_bounds((yl+2*a*z1-z2,yu+1+2*b*z1-z2),(1/b**2,1/a**2))
        candidates=[F(2*j+1,2) for j in range(ceil(low-F(1,2)),floor(high-F(1,2))+1)]
        rows.append(candidates)
        if not candidates:break
        assert len(candidates)==1
        last[i]=candidates[0]
        insert(i)
    expected=[[F(5,2)],[F(3,2)],[]] if shift==5 else [[]]
    assert rows==expected
    print(shift,'backward half-integers',rows)
