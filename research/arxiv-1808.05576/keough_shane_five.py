"""Exact induced-five-vertex certificate for Keough–Shane's domination bound."""
from collections import Counter
from itertools import product


def trace_multiplicities(rows):
    """Count restrictions having each nonempty set of possible witnesses."""
    counts = Counter()
    for trace in range(1 << len(rows)):
        witnesses = tuple(i for i, row in enumerate(rows) if trace & ~row == 0)
        if witnesses:
            counts[witnesses] += 1
    return counts.items()


def run():
    scale = 128
    path = [2, 5, 10, 4]  # The path with successive labels 0,1,2,3.
    for fifth in range(16):
        red = [r | ((fifth >> i & 1) << 4) for i, r in enumerate(path)] + [fifth]
        blue = [31 ^ (1 << i) ^ r for i, r in enumerate(red)]
        traces = [list(trace_multiplicities(rows)) for rows in (red, blue)]
        results = []
        for parity in (0, 1):
            target = 4 if parity == 0 else 6
            choices = range(-2, 2 + parity)
            contribution = [
                {a: 1 << (7 + (a if color == 0 else parity - 1 - a) - row.bit_count())
                 for a in choices}
                for color, rows in enumerate((red, blue)) for row in rows
            ]
            minimum = None
            for degrees in product(choices, repeat=5):
                if parity == 1 and all(a == 0 for a in degrees):
                    continue
                fibers = [[contribution[5 * c + i][a] for i, a in enumerate(degrees)]
                          for c in range(2)]
                score = sum(count * max(fibers[c][i] for i in witnesses)
                            for c in range(2) for witnesses, count in traces[c])
                minimum = score if minimum is None else min(minimum, score)
            assert minimum >= target * scale, (fifth, parity, minimum)
            results.append(minimum)
        print(f'{fifth:2d} {results[0]:4d} {results[1]:4d}')


def regular():
    """All 512 induced six-vertex extensions when every degree is (n-1)/2."""
    minimum = None
    for fifth, sixth in product(range(16), range(32)):
        path = [2, 5, 10, 4]
        rows5 = [r | ((fifth >> i & 1) << 4) for i, r in enumerate(path)] + [fifth]
        red = [r | ((sixth >> i & 1) << 5) for i, r in enumerate(rows5)] + [sixth]
        blue = [63 ^ (1 << i) ^ r for i, r in enumerate(red)]
        score = sum(count * max(1 << (7 - rows[i].bit_count()) for i in witnesses)
                    for rows in (red, blue)
                    for witnesses, count in trace_multiplicities(rows))
        minimum = score if minimum is None else min(minimum, score)
    print('regular six-vertex minimum', minimum)
    assert minimum >= 6 * 128


if __name__ == '__main__':
    run()
    regular()
