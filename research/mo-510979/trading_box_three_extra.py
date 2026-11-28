"""Check compressed flow obstructions and small sharpness witnesses exactly."""
from itertools import permutations, product
from pathlib import Path


def compressed_case(missing, tubes):
    branches = range(4)
    edges = [(x, y) for x in branches for y in range(x+1, 4) if (x, y) not in missing]
    for j, (a, b) in enumerate(tubes, 4):
        edges.extend([(a, j), (b, j)])
    size = 4 + len(tubes)
    edge_index = {frozenset(edge): i for i, edge in enumerate(edges)}

    def flow(path):
        vector = [0]*len(edges)
        for x, y in zip(path, path[1:]):
            i = edge_index[frozenset((x,y))]
            vector[i] += 1 if edges[i] == (x,y) else -1
        return tuple(vector)

    paths = [p for p in permutations(range(size))
             if all(frozenset((x,y)) in edge_index for x,y in zip(p,p[1:]))]
    cycles = [(*p,0) for p in paths if p[0] == 0 and p[1] < p[-1]
              and frozenset((p[-1],0)) in edge_index]
    flows = [flow(c) for c in cycles]
    # One private edge fixes the net signed multiplicity for each cycle.
    pivots = [next(i for i in range(len(edges)) if v[i]
                   and all(not w[i] for j,w in enumerate(flows) if j != k))
              for k,v in enumerate(flows)]
    checked = 0
    for signs in product((0,1), repeat=len(tubes)):
        oriented = [(a,b) if flip == 0 else (b,a) for (a,b),flip in zip(tubes,signs)]
        allowed = [p for p in paths if all(
            (p[0] != j or p[1] == b) and (p[-1] != j or p[-2] == a)
            for j,(a,b) in enumerate(oriented,4))]
        # Which signs of a cycle can come from an interior omission?
        directions = []
        for cycle in cycles:
            steps = set(zip(cycle,cycle[1:]))
            directions.append({1 if (a,j) in steps else -1 for j,(a,b) in enumerate(oriented,4)})
        rows = [[p for p in allowed if p[0] == v] for v in range(size)]
        for system in product(*rows):
            if len({p[-1] for p in system}) != size:
                continue
            checked += 1
            target = tuple(-sum(xs) for xs in zip(*(flow(p) for p in system)))
            net = [target[i]*cycle[i] for i,cycle in zip(pivots,flows)]
            if any(sum(z*c[i] for z,c in zip(net,flows)) != f for i,f in enumerate(target)):
                continue
            if any(z and (1 if z>0 else -1) not in ds for z,ds in zip(net,directions)):
                continue
            # The number of added paths is congruent mod 2 to the signed total.
            if (size+sum(net))%2:
                raise AssertionError((tubes,signs,system,net))
    return len(paths), len(cycles), checked


def verify_file():
    data = Path(__file__).with_name('trading_box_sparse.cert').read_text().strip()
    for block in data.split('\n\n'):
        header, *pairs = block.splitlines()
        n, expected_steps, expected_support = map(int,header.split())
        moves = [tuple(ord(v)-ord('A') for v in entry) for entry in ' '.join(pairs).split()]
        contents = list(range(n))
        visited = [{i} for i in contents]
        for a,b in moves:
            assert 0 <= a < n and 0 <= b < n and a != b
            contents[a], contents[b] = contents[b], contents[a]
            visited[a].add(contents[a])
            visited[b].add(contents[b])
        assert len(moves) == expected_steps and all(len(row)==n for row in visited)
        assert len({tuple(sorted(pair)) for pair in moves}) == expected_support
        print(f'{n} boxes, {len(moves)} trades, {expected_support} box pairs, all {n*n} visits')


if __name__ == '__main__':
    for missing,tubes in [([(0,1)],[(0,1)]),
                          ([(0,1),(2,3)],[(0,1),(2,3)]),
                          ([(0,1),(2,3)],[(0,2),(1,3)])]:
        print('Ordinary paths, cycles, balanced-endpoint selections:',compressed_case(missing,tubes))
    verify_file()
