"""Independent exhaustive verifier. Run python3 replay.py /path/to/gp."""
from pathlib import Path
import subprocess
import sys
import tempfile

def main():
    limit = 2**64 - 1
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
    work = [(2, 0)]
    values = []
    while work:
        n, i = work.pop()
        values.append(n)
        # Its factor list can append its largest prime or the next prime.
        for j in (i, i+1):
            child = n * primes[j]
            if child <= limit:
                work.append((child, j))
    values.sort()
    assert len(values) == 2537665
    assert all(a < b for a, b in zip(values, values[1:]))
    result = []
    # nextprime in PARI is a probable-prime search. Certify each separator;
    # if a probable prime lies beyond the right endpoint all earlier odds failed.
    with tempfile.TemporaryDirectory() as tmp:
        chunks = []
        for i in range(0, len(values)-1, 20000):
            block = values[i:i+20001]
            path = Path(tmp) / str(i)
            path.write_text(str(block))
            chunks.append(path)
        program = 'nchecked=0;\nchk(v)={for(i=1,#v-1,nchecked++;p=nextprime(v[i]+1);if(!isprime(p),error("uncertified"));if(p>=v[i+1],print(v[i]," ",v[i+1])))};\n'
        program += ''.join(f'chk(read("{path}"))\n' for path in chunks)
        program += f'if(nchecked!={len(values)-1},error("incomplete"));\n'
        run = subprocess.run([sys.argv[1], '-q', '-f'], input=program,
                             text=True, capture_output=True,check=True)
        if run.stderr.strip():
            raise RuntimeError(run.stderr[:2000])
        result = [tuple(map(int,line.split())) for line in run.stdout.splitlines()]
    assert result == [(32,36),(90,96),(480,486),(4608,4620)]
    print(len(values), result)

if __name__ == '__main__':
    main()
