"""All-index lower-bound certificate for OEIS A334811. Python 3, no dependencies."""
from functools import lru_cache
from itertools import product

def require(test):
    if not test:
        raise ValueError("failed certificate check")

def has_overlap(w):
    for i in range(len(w)):
        for p in range(1,(len(w)-i-1)//2+1):
            if w[i:i+p+1] == w[i+p:i+2*p+1]:
                return True
    return False

def borders(w):
    return sum(w[:k] == w[-k:] for k in range(1,len(w)))

def target(b):
    require(b >= 3)
    numerator = 17*4**(b-2)+4
    require(numerator % 6 == 0)
    return numerator//6

def normalized(first,last,exception):
    if first[0] == '1':
        table = str.maketrans('01','10')
        first,last = first.translate(table),last.translate(table)
    return first,last,exception

def mu(w):
    return ''.join('01' if c == '0' else '10' for c in w)

def minimum(table,key,bound):
    if key not in table or bound < table[key]:
        table[key] = bound

def make_seeds():
    seeds = {}
    def visit(w):
        if len(w)>26:
            return
        bad = has_overlap(w)
        if not bad or (not has_overlap(w[:-1]) and not has_overlap(w[1:])):
            b = borders(w)
            if len(w)>=10:
                state = normalized(w[:5],w[-5:],bad)
                minimum(seeds,(state,b),len(w))
            elif not bad and b>=3:
                require(len(w)>=target(b))
        if not bad:
            visit(w+'0')
            visit(w+'1')
    visit('0')
    words = [''.join(w) for w in product('01',repeat=5)]
    short = [w for w in words if not has_overlap(w)]
    for u,v in product(short,repeat=2):
        if u in ('00100','11011') or v in ('00100','11011'):
            b = sum(u[:k] == v[-k:] for k in range(1,6))
            minimum(seeds,(normalized(u,v,False),b),27)
    return seeds

@lru_cache(None)
def transitions(state):
    u,v,exception = state
    result = []
    for l,r in product(range(2),repeat=2):
        if exception and l+r == 0:
            continue
        first = mu(u)[l:l+5]
        last = mu(v)[5-r:10-r]
        gain = sum(first[:k] == last[-k:] for k in range(1,5)
                   if (l+r-k)%2 == 1)
        if l+r == 2 and u[0] == v[-1]:
            gain -= 1
        dest = normalized(first,last,exception and l+r == 1)
        result.append((dest,gain,l+r))
    return result

def verify():
    seeds = make_seeds()
    # These iterations only suggest candidate lower bounds, which are then
    # checked directly on all seeds and all transitions at every border count.
    table = seeds.copy()
    for _ in range(28):
        for (s,b),v in list(table.items()):
            for t,g,k in transitions(s):
                if 0<=b+g<=12:
                    minimum(table,(t,b+g),2*v-k)
    states = {s for s,b in table}
    def bound(s,b):
        if b < 5:
            return table.get((s,b))
        a = table.get((s,5))
        c = table.get((s,6))
        require((a is None) == (c is None))
        if a is None:
            return None
        z = (c-a)*4**(b-5)+4*a-c
        require(z%3 == 0)
        return z//3
    def all_b(slack,start):
        # From 8 on, finite slacks have the form A*4^(b-8)+B.
        for b in range(start,9):
            w = slack(b)
            require(w is None or w>=0)
        u,v = slack(8),slack(9)
        require((u is None) == (v is None))
        require(u is None or u<=v)
    def edge_slack(s,t,g,k,b):
        a = bound(s,b)
        if a is None or b+g<0:
            return None
        c = bound(t,b+g)
        require(c is not None)
        return 2*a-k-c
    for (s,b),v in seeds.items():
        require(bound(s,b) is not None and bound(s,b)<=v)
    edges = 0
    for s in states:
        for t,g,k in transitions(s):
            require(t in states and g>=-1)
            all_b(lambda b:edge_slack(s,t,g,k,b),0)
            edges += 1
        if not s[2]:
            all_b(lambda b:None if bound(s,b) is None else bound(s,b)-target(b),3)
    print(f'{len(seeds)} seed entries, {len(states)} states, {edges} labelled transitions: all inequalities verified.')

if __name__ == '__main__':
    verify()
