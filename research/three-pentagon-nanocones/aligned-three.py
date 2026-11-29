"""A side-three aligned sphere patch, specified by its oriented face cycles.

The vertex labels 0..20 run around the exterior. In sector i, P_i is the
common endpoint of two spokes, W_i receives one spoke, and B_i joins P_i
to W_{i-1} and W_i. The central hexagon alternates B_i and W_i.
"""
def outer(i):
    return i % 21

def P(i):
    return 21 + 3*(i % 3)

def W(i):
    return P(i) + 1

def B(i):
    return P(i) + 2

def cycles(permutation):
    unseen = set(permutation)
    result = []
    while unseen:
        start = min(unseen)
        row = []
        x = start
        while x in unseen:
            unseen.remove(x)
            row.append(x)
            x = permutation[x]
        assert x == start
        result.append(row)
    return result

exterior = [outer(-j) for j in range(21)]
central = [v for i in range(3) for v in (B(i), W(i))]
faces = [exterior, central]
for i in range(3):
    s = 7*i
    faces.extend([
        [P(i), outer(s), outer(s+1), outer(s+2), outer(s+3)],
        [P(i), outer(s+3), outer(s+4), outer(s+5), W(i), B(i)],
        [W(i), outer(s+5), outer(s+6), outer(s+7), P(i+1), B(i+1)],
    ])

# A dart is its ordered pair of endpoints; this presentation enforces the
# source simple-edge clause once each directed pair is seen exactly once.
face = {}
for row in faces:
    assert len(set(row)) == len(row)
    for i, tail in enumerate(row):
        tip = row[(i+1) % len(row)]
        dart = (tail, tip)
        assert tail != tip and dart not in face
        face[dart] = (tip, row[(i+2) % len(row)])
flip = {d: d[::-1] for d in face}
turn = {d: face[flip[d]] for d in face}
darts = set(face)
assert set(turn.values()) == set(flip.values()) == set(face.values()) == darts
assert all(flip[flip[d]] == d and flip[d] != d for d in darts)
assert all(face[d] == turn[flip[d]] for d in darts)
vertices = {v for d in darts for v in d}
assert len(vertices) == 30 and len(darts) == 78
vertex_orbits = [{d[0] for d in cyc} for cyc in cycles(turn)]
assert len(vertex_orbits) == len(vertices) and all(len(o) == 1 for o in vertex_orbits)
face_orbits = cycles(face)
assert sorted(len(f) for f in face_orbits) == [5]*3 + [6]*7 + [21]
assert len(vertices) + len(face_orbits) == len(darts)//2 + 2
assert all(len({d[0] for d in f}) == len(f) for f in face_orbits)

# Connectivity after deletion of each possible source vertex, plus the
# original graph (excluded=None). Same-vertex dart steps connect the darts
# above every surviving vertex, so this also checks the lifted source paths.
for excluded in [None] + sorted(vertices):
    keep = vertices - {excluded}
    component = {min(keep)}
    while True:
        enlarged = component | {v for u,v in darts if u in component and v in keep}
        if enlarged == component:
            break
        component = enlarged
    assert component == keep

out = next(f for f in face_orbits if len(f) == 21)
out_set = set(out)
degree = {v: sum(d[0] == v for d in darts) for v in vertices}
assert all(degree[v] == 3 or (degree[v] == 2 and v in exterior) for v in vertices)
word = [degree[d[0]] for d in out]
expected = ([2] + [2,3]*3)*3
assert any(word[i:] + word[:i] == expected for i in range(21))
inside = [f for f in face_orbits if len(f) != 21]
def contacts(f):
    return sum(flip[d] in out_set for d in f)
assert all((len(f) == 5) == (contacts(f) == 3) for f in inside if contacts(f))
assert sum(contacts(f) == 3 for f in inside) == 3
assert [set(f) for f in inside if not contacts(f)] == [
    {(central[i], central[(i+1)%6]) for i in range(6)}
]

# The explicit order-three turn of the three sectors preserves the label
# rotation, and shifts the exterior face by one of the two seven-dart turns.
def rotate(v):
    return (v+7)%21 if v<21 else 21+(v-21+3)%9
def act(d):
    return tuple(map(rotate,d))
assert all(act(d) in darts and act(act(act(d))) == d and act(d) != d for d in darts)
assert all(act(turn[d]) == turn[act(d)] and act(flip[d]) == flip[act(d)] for d in darts)
assert all(act(out[i]) == out[(i+14)%21] for i in range(21))
print("30 vertices, 39 edges, 11 faces; three long-contact pentagons, one core hexagon, exterior shift 14.")
