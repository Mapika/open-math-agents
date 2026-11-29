"""Check 2(m-1)=3 phi(m) at the necessary multiples of 5 in the complete Class A table to 10^24.

Usage: python3 class-index.py carmichaels_A.7z [7z-executable]
Requires GNU factor and a 7-Zip extractor. Python 3.10 or newer.
"""
from collections import Counter
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
from subprocess import run
from sys import argv
from tempfile import TemporaryDirectory, TemporaryFile


def scan(directory):
    files=sorted(directory.glob('carmichaels_*_*_A.txt'))
    assert len(files)==141
    counts=Counter()
    distinct_factors=set()
    matches=[]
    with TemporaryFile('w+b') as data:
        for filename in files:
            _, k, digits, _=filename.stem.split('_')
            k=int(k)
            previous=0
            with filename.open('rb') as file:
                for line in file:
                    s=line.rstrip()
                    counts['all']+=1
                    assert len(s)==int(digits)
                    m=int(s)
                    assert previous<m<10**24
                    previous=m
                    if s[-1:]!=b'5':
                        continue
                    counts['multiple of 5']+=1
                    # m-1=6*phi(m/5), and m/5 has k-1 distinct odd factors.
                    if (m-1)%(3*2**k)==0:
                        counts['eligible']+=1
                        data.write(s+b'\n')
        data.seek(0)
        with TemporaryFile('w+b') as output:
            run(['factor'],stdin=data,stdout=output,check=True)
            data.seek(0)
            output.seek(0)
            for m_in, line in zip(data,output,strict=True):
                m=int(m_in)
                lhs,rhs=line.split(b':')
                factors=list(map(int,rhs.split()))
                assert m==int(lhs)==prod(factors) and len(set(factors))==len(factors)
                distinct_factors.update(factors)
                if 2*(m-1)==3*prod(p-1 for p in factors):
                    matches.append(m)
    # Prove primality of every returned factor by trial division by sieved primes.
    limit=isqrt(max(distinct_factors))
    mark=bytearray([1])*(limit+1)
    mark[0:2]=b'\x00\x00'
    for i in range(2,isqrt(limit)+1):
        if mark[i]:
            mark[i*i::i]=bytes((limit-i*i)//i+1)
    primes=[p for p in range(2,limit+1) if mark[p]]
    for p in distinct_factors:
        assert p>=2
        for r in primes:
            if r*r>p:break
            assert p%r
    print('entries',counts['all'],'multiples of 5',counts['multiple of 5'],
          'eligible',counts['eligible'],'verified primes',len(distinct_factors),
          'largest factor',max(distinct_factors),'matches',matches)


def main():
    source=Path(argv[1]).resolve()
    digest=sha256()
    with source.open('rb') as file:
        while block:=file.read(2**20):
            digest.update(block)
    assert digest.hexdigest()=='159f07a7ecc2ce91be12456edb98bd436901ceb69d420a5dc3c7622566a5d883'
    with TemporaryDirectory() as name:
        run([argv[2] if len(argv)>2 else '7z','x','-y','-o'+name,str(source)],check=True)
        scan(Path(name))

if __name__=='__main__':
    main()
