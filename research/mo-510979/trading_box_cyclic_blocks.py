"""Test endpoint and intermediate incidence constraints without using the proof."""
from itertools import permutations


def odd(p):
    return sum(x > y for i,x in enumerate(p) for y in p[i+1:]) % 2 == 1


def history_exists(s):
    n = len(s)
    m = n//2
    powers = [tuple(range(n))]
    for _ in range(m):
        powers.append(tuple(s[x] for x in powers[-1]))
    used = [{powers[r][(x-r) % n] for r in range(m+1)} for x in range(n)]
    if any(len(row) != m+1 for row in used):
        return False

    def fill(y):
        if y == n:
            return True
        for physical in range(n):
            arrivals = [((y+r) % n,powers[r][physical]) for r in range(m)]
            if any(b in used[t] for t,b in arrivals):
                continue
            for t,b in arrivals:
                used[t].add(b)
            if fill(y+1):
                return True
            for t,b in arrivals:
                used[t].remove(b)
        return False
    return fill(0)


if __name__ == '__main__':
    # Label boxes by the initial token, so f(x)=x; only s must be enumerated.
    for n in (5,7):
        checks = feasible = 0
        for s in permutations(range(n)):
            if odd(s):
                checks += 1
                feasible += history_exists(s)
        print(f'Order {n}: {feasible} feasible incidence arrays among {checks} odd permutations.')
        if n % 4 == 3:
            assert not feasible
