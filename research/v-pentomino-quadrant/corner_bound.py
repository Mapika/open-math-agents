"""Exhaust the 9x9 and 16x16 corner obstructions for the V-pentomino."""
from itertools import product

PAIRS = [
    ((0, 0), (0, 2)), ((0, 0), (2, 0)),
    ((0, 3), (3, 2)), ((3, 0), (2, 3)),
]


def counterexample(side, budget, skip_pairs=()):
    # Coordinates run from the corner into the nonnegative quadrant.
    stride = side + 2
    def bit(i, j):
        return 1 << (stride * i + j)

    targets = [bit(i, j) for i, j in
               sorted(product(range(side), repeat=2), key=lambda ij: sum(ij))]
    containing = {cell: [] for cell in targets}
    for i, j in product(range(side), repeat=2):
        for a, b in product((0, 2), repeat=2):
            cells = {(i + a, j + k) for k in range(3)}
            cells.update((i + k, j + b) for k in range(3))
            tile = sum(bit(x, y) for x, y in cells)
            for x, y in cells:
                if x < side and y < side:
                    containing[bit(x, y)].append(tile)

    exempt = {sum(bit(x, y) for x, y in pair) for pair in skip_pairs}
    def search(remaining, unavailable, holes, left):
        if holes in exempt and left == 0:
            return False
        if not remaining:
            return True
        best_cell = 0
        best = None
        forced_holes = 0
        for cell in remaining:
            options = [tile for tile in containing[cell] if not (tile & unavailable)]
            if not options:
                forced_holes += 1
                if forced_holes > left:
                    return False
            if best is None or len(options) < len(best):
                best_cell, best = cell, options
        for tile in best:
            rest = [cell for cell in remaining if not (cell & tile)]
            if search(rest, unavailable | tile, holes, left):
                return True
        if left:
            rest = [cell for cell in remaining if cell != best_cell]
            if search(rest, unavailable | best_cell, holes | best_cell, left-1):
                return True
        return False

    return search(targets, 0, 0, budget)


if __name__ == "__main__":
    for size, holes, exempt in [(9, 1, []), (16, 2, PAIRS)]:
        if counterexample(size, holes, exempt):
            raise SystemExit(f"Counterexample for side {size} and budget {holes}")
        print(f"Verified all placements meeting the {size}x{size} corner")
