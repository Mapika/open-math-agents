"""Check the finite table for the two-hole V-pentomino packing of the quadrant."""

TABLE = (
    "A.D..B..A..B..A..B..A",
    ".A.D..C..A..C..A..C..",
    "........D..C..D..C..D",
    "C....................",
    ".B..B..C.............",
    "..D..C..B..A..B..A..B",
    "A.........D..A..D..A.",
    ".C....D..C..D..C..D..",
    "..B..A...............",
    "C....................",
    ".B....B..A..B..A..B..",
    "....B..C..A..C..A..C.",
    "A.D..C...D..C..D..C..",
    ".A...................",
    "......D..............",
    "C.B..A...B..A..B..A..",
    ".B.....D..C..B..C..B.",
    "......A....D..C..D..C",
    "A.D..C...............",
    ".A.....B..C..........",
    "......D....B.........",
    "C.B..A...............",
    ".B.....D..A..........",
    "......A....C.........",
    "A.D..C...............",
    ".A.....B..C..........",
    "......D....B.........",
)

CORNERS = {"A": (0, 0), "B": (0, 2), "C": (2, 0), "D": (2, 2)}


def anchor(row, col):
    if row < 0 or col < 0:
        return "."
    steps = max(0, min((row - 13) // 5, (col - 7) // 5))
    row -= 5 * steps
    col -= 5 * steps
    if row >= 21:
        row = 21 + (row - 21) % 6
    if col >= 15:
        col = 15 + (col - 15) % 6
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
    assert len(TABLE) == 27 and all(len(line) == 21 for line in TABLE)
    holes = {(0, 3), (3, 2)}
    for row in range(34):
        for col in range(28):
            assert multiplicity(row, col) == int((row, col) not in holes)
    print("952 multiplicities checked; holes (0, 3) and (3, 2).")
