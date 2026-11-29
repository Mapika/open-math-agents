"""Audit the geometry and auxiliary cardinality clauses of all seven side-33 DIMACS inputs.

Usage: python3 audit33.py PATH_TO_CNFS PATH_TO_PACKING_JSON

Uses only the standard library. It checks the implication from a geometric packing
to CNF satisfiability, independently of the SAT cardinality-encoding library.
Replay the actual refutations with lrat-check as a separate step.
"""
import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path

CAPS = ((3,3,3,3,2),(3,3,3,4,1),(3,3,3,5,0),(3,3,4,4,0),(3,4,4,3,0))
PAIR = ({(0,0),(2,0)}, {(0,3),(3,2)})

def require(condition, message):
    if not condition:
        raise ValueError(message)

def check_cover_clauses(path, case):
    with path.open() as source:
        label, fmt, variables, count = source.readline().split()
        require((label, fmt) == ('p', 'cnf'), 'DIMACS header')
        clauses = []
        for line in source:
            row = tuple(map(int, line.split()))
            require(row and row[-1] == 0 and all(0 < abs(v) <= int(variables) for v in row[:-1]), 'invalid literal')
            clauses.append(row[:-1])
    require(len(clauses) == int(count), 'DIMACS clause count')
    incident = defaultdict(list)
    for x,y,dr,dc in product(range(33),range(33),(-1,1),(-1,1)):
        # Start at the arm junction and walk in the two signed directions.
        if not (0 <= x+2*dr < 33 and 0 <= y+2*dc < 33):
            continue
        top, left = min(x,x+2*dr), min(y,y+2*dc)
        tile = 1 + ((31*top+left)*2+(dr<0))*2+(dc<0)
        for cell in {(x,y),(x+dr,y),(x+2*dr,y),(x,y+dc),(x,y+2*dc)}:
            incident[cell].append(tile)
    require({v for row in incident.values() for v in row} == set(range(1,3845)), 'placement variables')
    groups = [[] for _ in range(5)]
    var, pos = 3844, 0
    for x,y in product(range(33),repeat=2):
        options = sorted(incident[x,y])
        group = 4 if x==16 or y==16 else 2*(x>16)+(y>16)
        forced_corner = case < 2 and group == 0
        if not forced_corner:
            var += 1
            groups[group].append(var)
            options.append(var)
        if forced_corner and (x,y) in PAIR[case]:
            expected = [(-v,) for v in options]
        else:
            expected = [tuple(options)] + [(-v,-w) for v,w in combinations(options,2)]
        require(clauses[pos:pos+len(expected)] == expected, f'incidences at {(x,y)}')
        pos += len(expected)
    return groups, clauses[pos:]

def horn_bounds(clauses, inputs):
    # A Horn rule with head y forces y when all antecedents are true. Start from
    # the true inputs and close under the rules. This is a satisfying auxiliary
    # assignment unless an all-negative clause has all its antecedents true.
    base = {v:(1<<i,1) for i,v in enumerate(inputs)}
    rules, forbidden = defaultdict(list), []
    for clause in clauses:
        heads = [v for v in clause if v>0]
        body = [-v for v in clause if v<0]
        require(len(heads)<=1 and 1<=len(body)<=2, 'unexpected counter syntax')
        if heads:
            require(heads[0] not in base, 'counter attempts to force input')
            rules[heads[0]].append(body)
        else:
            forbidden.append(body)

    @cache
    def derive(v):
        if v in base:
            return base[v]
        require(v in rules, f'undefined counter literal {v}')
        # Each alternative rule gives a necessary set/weight bound for that
        # derivation. Their union and minimum work for every derivation.
        support, weights = 0, []
        for body in rules[v]:
            bits, weight = conjunction(body)
            support |= bits
            weights.append(weight)
        return support, min(weights)

    def conjunction(body):
        x,k = derive(body[0])
        if len(body)==1:
            return x,k
        y,l = derive(body[1])
        return x|y, max(k,l,k+l-(x&y).bit_count())

    return derive, [conjunction(body) for body in forbidden]

def check_case(path, case):
    groups, clauses = check_cover_clauses(path,case)
    used_variables = set(range(1, 3845)) | set(sum(groups,[]))
    def check_namespace(block, allowed_inputs):
        heads = {v for c in block for v in c if v>0}
        bodies = {-v for c in block for v in c if v<0}
        require(not (heads & used_variables), 'counter reuses a variable')
        require(bodies <= heads | set(allowed_inputs), 'counter uses an external input')
        used_variables.update(heads)
        return heads

    if case >= 2:
        inputs = sum(groups,[])
        check_namespace(clauses, inputs)
        _, prohibitions = horn_bounds(clauses,inputs)
        masks, start = [], 0
        for region in groups:
            masks.append(((1<<len(region))-1)<<start)
            start += len(region)
        for support,weight in prohibitions:
            ix = [i for i,mask in enumerate(masks) if support & ~mask == 0]
            require(len(ix)==1 and weight>CAPS[case-2][ix[0]], 'counter excludes an allowed profile')
        print(f'Case {case}: {len(prohibitions)} prohibitions exceed their region budgets')
        return

    starts = []
    for region in groups[1:]:
        vs = set(region)
        starts.append(next(i for i,c in enumerate(clauses) if any(abs(v) in vs for v in c)))
    require(starts[0]==0 and starts==sorted(starts), 'inner counter boundaries')
    outer = clauses[starts[-1]:]
    references = {-v for c in outer for v in c if v<0}
    inputs = list(groups[4])
    for i,(start,end) in enumerate(zip(starts,starts[1:])):
        inner = clauses[start:end]
        heads = check_namespace(inner, groups[1+i])
        derive, prohibitions = horn_bounds(inner,groups[1+i])
        require(not prohibitions, 'inner counter forbids an input pattern')
        ports = sorted(heads & references)
        require(sorted(derive(v)[1] for v in ports)==list(range(3,10)), 'incorrect exported thresholds')
        inputs.extend(ports)
    check_namespace(outer, inputs)
    _,prohibitions = horn_bounds(outer,inputs)
    require(all(weight>6 for _,weight in prohibitions), 'outer counter rejects six excess holes')
    print(f'Case {case}: all three interfaces require 3–9 holes; {len(prohibitions)} outer prohibitions require seven inputs')

def check_geometry(packing):
    board = set(product(range(33),repeat=2))
    free = set(board)
    witness = json.loads(packing.read_text())
    require(witness['N']==33 and len(witness['tiles'])==214, 'packing dimensions')
    for r,c,a,b in witness['tiles']:
        require(a in (-1,1) and b in (-1,1),'bad orientation')
        tile = {(r+a,c+t) for t in (-1,0,1)} | {(r+t,c+b) for t in (-1,0,1)}
        require(len(tile)==5 and tile<=free,'invalid or overlapping placement')
        free -= tile
    require(len(free)==19 and free==set(map(tuple,witness['holes'])),'inconsistent hole list')
    profiles=set()
    for cap in CAPS:
        for transpose,flip_x,flip_y in product([False,True],repeat=3):
            transformed = []
            for x,y in product(range(2),repeat=2):
                if transpose:
                    x,y=y,x
                transformed.append(cap[2*(1-x if flip_x else x)+(1-y if flip_y else y)])
            profiles.add((*transformed,cap[-1]))
    all_profiles = {(*a,14-sum(a)) for a in product(range(3,6),repeat=4) if sum(a)<=14}
    require(profiles==all_profiles,'missing corner profile')
    for pair in ({(0,0),(0,2)}, {(0,0),(2,0)}, {(0,3),(3,2)}, {(3,0),(2,3)}):
        require(pair in PAIR or {(y,x) for x,y in pair} in PAIR, 'missing corner-pair orientation')
    print(f'214 disjoint placements, 19 holes, {len(all_profiles)} labeled cap profiles')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cnf_dir', type=Path)
    parser.add_argument('packing', type=Path)
    args=parser.parse_args()
    check_geometry(args.packing)
    for case in range(7):
        check_case(args.cnf_dir/f'case-{case}.cnf',case)
