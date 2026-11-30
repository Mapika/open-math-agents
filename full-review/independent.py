"""Independent off-axis Arb certificate. Run after generating tiles, binary jobs and roots."""
from pathlib import Path
from flint import fmpq as Q,arb as R,acb as C,ctx
from multiprocessing import Pool
from struct import iter_unpack
D=Path(__file__).parent
M=6852224
E=(2,4,22,1130)
def enclosure():
    # Opposite signs on a strict dyadic bracket for the unique short pole 1/p.
    p=R(5)
    for _ in range(12):
        f=p-5-1/p+sum(p**(-e) for e in E)
        df=1+p**-2-sum(e*p**(-e-1) for e in E)
        p=R((p-f/df).mid())
    v=R(2)**-140
    F=lambda x: x-5-1/x+sum(x**(-e) for e in E)
    assert F(p-v)<0<F(p+v)
    q=(p-v).union(p+v)
    assert abs(q-R(float.fromhex('0x1.49ea8d4af5868p+2'))) < R(2)**-50
    return q
def measure(row):
    k,l,h,t,n,*_=row
    ctx.prec=176
    r=(R(t)/10**12).exp()
    q=enclosure()
    b=5-abs(r-1/r)-sum(r**e for e in E)
    # Rotate every node by pi/N rather than reusing the original roots. A full N-shift
    # changes the sign of the alias; the same absolute alias estimate applies.
    roots=[None]*n
    for j in range(n//2):
        omega=C(R(Q(2*j+1,n))).exp_pi_i()
        z=r*omega
        B=5+z-1/z-sum(z**e for e in E)
        v=(1+z)*(1-q*z)**2*(b/B)**k
        roots[j],roots[n-1-j]=v,v.conjugate()
    # Use the inverse DFT, reflected output modulo N, hence already divided by N.
    out=C.dft(roots,inverse=True)
    lo=min((out[(-s)%n]*C(R(Q(-s,n))).exp_pi_i()).real.lower() for s in range(l,h+1))
    assert lo>R('2e-21'),(row,lo)
    return k,l,h,float(lo)
def parameters():
    ctx.prec=176
    rows=[tuple(map(int,x.split())) for x in (D/'all.tiles').read_text().splitlines()]
    packed=list(iter_unpack('iiiiq8d',(D/'all.bin').read_bytes()))
    assert len(rows)==len(packed)==22406
    position=11*M; max_alias=R(0)
    for row,raw in zip(rows,packed):
        k,l,h,t,n,tl,tr=row
        assert k*M+l==position and 0<=l<=h<M and raw[:5]==(k,l,h,n,t)
        position=k*M+h+1
        assert n&(n-1)==0 and n>=h-l+1 and 512<=n<=2**27
        assert tl<t<tr
        u=R(Q(t,10**12));r=u.exp()
        b=lambda z: 5-abs(z-1/z)-sum(z**e for e in E)
        B=b(r)
        v=(r,r-1/r,r+1/r,*(r**e for e in E),B)
        assert all(abs(a-R(bi))<R(2)**-49 for a,bi in zip(v,raw[5:]))
        assert R('.747')<r<R('1.001') and R(2)**-10<B<4 and r+1/r<3
        assert sum(r**e for e in E)<5
        for tt,s0 in ((tl,h-n),(tr,l+n)):
            y=R(Q(tt,10**12));rr=y.exp()
            assert R('.2')<rr<R('1.001') and b(rr)>0
            mag=(1+rr)*(1+rr*R('5.17'))**2
            start=mag*(B/b(rr))**k*((u-y)*s0).exp()
            series=start/(1-(-abs(u-y)*n).exp())
            assert series<R('1e-22')
            if series>max_alias: max_alias=series
    assert position==702*M
    print('22406 tiles, independent binary parameter comparison and both alias bounds. Largest one-sided alias',max_alias,flush=True)
    # Verify both compact root tables as exponentials of rational multiples of pi.
    roots=list(iter_unpack('dd',(D/'roots.bin').read_bytes())); assert len(roots)==32768
    for j,(re,im) in enumerate(roots):
        w=C(R(Q(2*(j%16384),16384 if j<16384 else 2**28))).exp_pi_i()
        assert abs(R(re)-w.real)<R(2)**-52 and abs(R(im)-w.imag)<R(2)**-52
    print('32768 independently enclosed seed roots; short pole',enclosure(),flush=True)
    return rows
if __name__=='__main__':
    rows=parameters()
    import sys,re
    if len(sys.argv)>1:
        failures=set()
        for name in sys.argv[1:]:
            for k,s in re.findall(r'^FAIL k=(\d+) s=(\d+)\.\.',Path(name).read_text(),flags=re.M):
                failures.add((int(k),int(s)))
        selected=[t for t in rows if t[:2] in failures]
        assert len(selected)==len(failures)==20
        with Pool(10) as p:
            for val in p.imap_unordered(measure,selected): print(*val,flush=True)
