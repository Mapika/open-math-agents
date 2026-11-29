"""Check the finite table for the two-hole V-pentomino packing of the quadrant."""

TABLE = (
    ".B..A..B..A..B.",
    "B..D..B..D..B..",
    ".C..D..C..D..C.",
    "C..............",
    "...............",
    ".D..B..A..B..A.",
    "A.D..C..B..C..B",
    "......D..C..D..",
    ".C.............",
    "C.B..C.........",
    "......B..A..B..",
    ".D......D..A..D",
    "A...B..C..D..C.",
    "..D..C.........",
    ".A.............",
    "C..............",
    "..B..A.........",
    ".D.............",
    "A..............",
    "..D..C.........",
    ".A.............",
    "C..............",
)

CORNERS = {"A": (0, 0), "B": (0, 2), "C": (2, 0), "D": (2, 2)}


def anchor(row, col):
    if row < 0 or col < 0:
        return "."
    steps = max(0, min((row - 3) // 10, (col - 1) // 5))
    row -= 10 * steps
    col -= 5 * steps
    if row >= 16:
        row = 16 + (row - 16) % 6
    if col >= 9:
        col = 9 + (col - 9) % 6
    return TABLE[row][col]


def multiplicity(row, col):
    count = 0
    for dr in range(3):
        for dc in range(3):
            corner = CORNERS.get(anchor(row - dr, col - dc))
            if corner and (dr == corner[0] or dc == corner[1]):
                count += 1
    return count


if __name__ == "__main__":
    assert len(TABLE) == 22 and all(len(line) == 15 for line in TABLE)
    holes = {(0, 0), (2, 0)}
    for row in range(34):
        for col in range(22):
            assert multiplicity(row, col) == int((row, col) not in holes)
    print("748 multiplicities checked; holes (0, 0) and (2, 0).")
