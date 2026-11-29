"""Replay the unrestricted V-pentomino upper certificates at sides 32 through 36."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from exclude import cnf

def digest(path):
    h = sha256()
    with path.open('rb') as fp:
        for block in iter(lambda: fp.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('sides', type=int, nargs='*', default=list(range(32,37)))
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='lrat-check')
    args = parser.parse_args()
    manifest = json.loads(Path(__file__).with_name('manifest.json').read_text())
    for side in args.sides:
        for pattern in (0,1):
            entry = manifest[f'{side}-{pattern}']
            with TemporaryDirectory() as directory:
                encoding = Path(directory)/'board.cnf'
                trace = Path(directory)/'proof.lrat'
                cnf(side, pattern, encoding)
                if digest(encoding) != entry['cnf_sha256']:
                    raise RuntimeError(f'CNF digest mismatch at {side}, pattern {pattern}')
                solve = subprocess.run([args.solver, '-q', '--lrat','--no-binary',
                                        str(encoding), str(trace)],capture_output=True, text=True)
                if solve.returncode != 20 or 's UNSATISFIABLE' not in solve.stdout.splitlines():
                    raise RuntimeError(f'No refutation at {side}, pattern {pattern}')
                verify = subprocess.run([args.checker,str(encoding),str(trace)],
                                        capture_output=True, text=True, check=True)
                if 'c VERIFIED' not in verify.stdout.splitlines():
                    raise RuntimeError(f'Invalid LRAT at {side}, pattern {pattern}')
                reference = digest(trace) == entry['lrat_sha256']
                print(f'Side {side}, pattern {pattern}: verified; reference trace match {reference}',
                      flush=True)

if __name__ == '__main__':
    main()
