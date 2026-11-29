"""Compare the compiled verifier to the untransformed recurrence, using only Python integers."""
from pathlib import Path
import subprocess
import sys

def original_block(k, modulus):
    a=[1]*k
    m=k//2
    def numerator(n):
        return sum(a[n-j]*a[n-k+j] for j in range(1,m+1))
    for n in range(k,2*k):
        a.append(numerator(n)%modulus)
    return a,numerator

def expected(k):
    m=k//2
    _, numerator=original_block(k,m)
    r=numerator(2*k)%m
    if r:
        return r,0
    q=2*m-1
    a,numerator=original_block(k,q)
    a.append(pow(m,-1,q)*numerator(2*k)%q)
    return 0,numerator(2*k+1)%q

if __name__=="__main__":
    exe=Path(sys.argv[1] if len(sys.argv)>1 else "./verify").resolve()
    hi=int(sys.argv[2]) if len(sys.argv)>2 else 512
    text=subprocess.check_output([str(exe),"8",str(hi),"--all-residues"],text=True)
    rows=[tuple(map(int,line.split()[1:])) for line in text.splitlines() if line.startswith("residues ")]
    assert list(k for k,_,_ in rows)==list(range(8,hi+1))
    for k,r,s in rows:
        assert (r,s)==expected(k),k
    print(f"Literal recurrence agrees at all {len(rows)} orders in [8,{hi}].")
