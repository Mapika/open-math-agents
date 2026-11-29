#!/usr/bin/env python3
"""Build a canonical CNF, regenerate an LRAT trace and check it independently."""
import argparse
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

BASE = Path(__file__).resolve().parent


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def write_cnf(n, cut_masks, output):
    vertices = range(1, n + 1)
    arcs = sorted(((x, y) for x in vertices for y in vertices
                   if (y - x) % 3 == 1 and abs(x - y).bit_count() == 1),
                  key=lambda edge: (edge[0], abs(edge[1] - edge[0])))
    clauses = []
    for v in vertices:
        incoming = [(x, i) for i, (x, y) in enumerate(arcs, 1) if y == v]
        outgoing = [(y, i) for i, (x, y) in enumerate(arcs, 1) if x == v]
        for group in (incoming, outgoing):
            choices = [i for _, i in group]
            clauses.append(choices)
            clauses.extend([-a, -b] for a, b in itertools.combinations(choices, 2))
        for left, i in incoming:
            for right, j in outgoing:
                a, b, c = sorted((left, v, right))
                if b - a != c - b:
                    clauses.append([-i, -j])
    for encoded in cut_masks:
        s = int(encoded, 16)
        if not 0 < s < 2**n - 1:
            raise ValueError(f'invalid proper-subset mask for {n}: {encoded}')
        inside = {v for v in vertices if s & (1 << (v - 1))}
        clauses.append([i for i, (x, y) in enumerate(arcs, 1)
                        if x in inside and y not in inside])
    with output.open('w', newline='\n') as f:
        f.write(f'p cnf {len(arcs)} {len(clauses)}\n')
        for clause in clauses:
            f.write(' '.join(map(str, clause)) + ' 0\n')


def verified(n, masks, reference, args, dest):
    cnf = dest / f'n{n}.cnf'
    lrat = dest / f'n{n}.lrat'
    write_cnf(n, masks, cnf)
    if digest(cnf) != reference['cnf_sha256']:
        raise RuntimeError(f'n={n}: canonical CNF digest mismatch')
    if args.cnf_only:
        print(f'{n}: CNF matches', flush=True)
        return
    with (dest / f'n{n}.solver.log').open('w') as log:
        rc = subprocess.run([args.cadical, '--lrat', '--no-binary', str(cnf), str(lrat)],
                            stdout=log, check=False).returncode
    if rc != 20:
        raise RuntimeError(f'n={n}: solver returned {rc}')
    result = subprocess.run([args.checker, str(cnf), str(lrat)], check=True,
                            capture_output=True, text=True)
    if 'c VERIFIED' not in result.stdout.splitlines():
        raise RuntimeError(f'n={n}: missing LRAT verification: {result.stdout}')
    proof_sha = digest(lrat)
    print(f'{n}: UNSAT, LRAT verified, SHA-256 {proof_sha}', flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('sizes', nargs='*', type=int, help='default: 6,12,...,234')
    p.add_argument('--cadical', default='cadical')
    p.add_argument('--checker', default='lrat-check')
    p.add_argument('--cnf-only', action='store_true', help='rebuild and hash the CNF only')
    p.add_argument('--keep', type=Path, help='retain CNF, solver log and proof per size')
    args = p.parse_args()
    if not args.cnf_only:
        for arg in ('cadical', 'checker'):
            name = getattr(args, arg)
            binary = shutil.which(name)
            if not binary:
                p.error(f'executable missing: {name}')
            setattr(args, arg, str(Path(binary).resolve()))
    with gzip.open(BASE / 'cuts.json.gz', 'rt') as f:
        cuts = json.load(f)
    refs = json.loads((BASE / 'manifest.json').read_text())
    sizes = args.sizes or list(range(6, 235, 6))
    for n in sizes:
        if str(n) not in cuts or str(n) not in refs:
            p.error(f'certificate not bundled for n={n}')
        if args.keep:
            args.keep.mkdir(parents=True, exist_ok=True)
            verified(n, cuts[str(n)], refs[str(n)], args, args.keep)
        else:
            with tempfile.TemporaryDirectory(prefix=f'ap{n}_') as tmp:
                verified(n, cuts[str(n)], refs[str(n)], args, Path(tmp))


if __name__ == '__main__':
    main()
