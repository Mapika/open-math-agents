"""Read Pinch's published c21.gz and check the 5v candidates with exact integers.

Usage: python3 scan-pinch.py c21.gz. Requires GNU coreutils factor.
"""
from collections import Counter
from gzip import open as open_gzip
from hashlib import md5
from math import isqrt, prod
from pathlib import Path
from subprocess import run
from sys import argv
from tempfile import TemporaryFile

def main(path):
    with path.open('rb') as f:
        checksum = md5()
        while chunk := f.read(2**20):
            checksum.update(chunk)
    if checksum.hexdigest() != '4dd51363fe05cbd54ba109aab86a66fd':
        raise ValueError("Archive differs from Pinch's Zenodo deposit")

    counts = Counter()
    prime_factors = set()
    previous = 0
    matches = []
    with open_gzip(path, 'rt') as archive, TemporaryFile('w+t') as candidates:
        for line in archive:
            m = int(line)
            assert previous < m < 10**21
            previous = m
            counts['all'] += 1
            if m % 5 == 0:
                counts['multiple of 5'] += 1
                if m % 24 == 1:
                    print(m, file=candidates)
                    counts['eligible'] += 1
        candidates.seek(0)
        with TemporaryFile('w+t') as factored:
            run(['factor'], stdin=candidates, stdout=factored, check=True)
            candidates.seek(0)
            factored.seek(0)
            for raw, line in zip(candidates, factored, strict=True):
                m = int(raw)
                colon, factors = line.split(':')
                ps=list(map(int, factors.split()))
                assert m == int(colon) == prod(ps) and len(set(ps)) == len(ps)
                prime_factors.update(ps)
                if 2*(m-1) == 3*prod(p-1 for p in ps):
                    matches.append(m)
    # Independent, elementary validation of every distinct factor handed back by GNU.
    for p in prime_factors:
        assert p>=2 and all(p%d for d in range(2,isqrt(p)+1))
    print('entries', counts['all'], 'multiples of 5', counts['multiple of 5'],
          'eligible', counts['eligible'], 'distinct verified factors', len(prime_factors),
          'largest factor', max(prime_factors), 'matches', matches)
    return matches

if __name__ == '__main__':
    main(Path(argv[1]))
