"""Compare every published first-order irregular index for the covered primes."""
import gzip
import sys
import tarfile

def old(path):
    with gzip.open(path,'rt') as f:
        for line in f:
            fields=line.split(';')[0].split()
            if fields:
                yield [int(fields[0])]+sorted(int(q.split(':')[0]) for q in fields[1:])

def newer(path):
    with tarfile.open(path,'r|bz2') as f:
        for m in f:
            if m.name.endswith('/indices.txt'):
                for line in f.extractfile(m):
                    data=list(map(int,line.split()))
                    if data[0]>39*2**22:
                        return
                    yield data

def polypair(path,mode):
    for row in (old if mode=='old' else newer)(path):
        if row[0]==2 or 63917461<=row[0]<=64984559 or 153567569<=row[0]<=153660851:
            continue
        print(' '.join(map(str,row)))

if __name__=='__main__':polypair(sys.argv[2],sys.argv[1])
