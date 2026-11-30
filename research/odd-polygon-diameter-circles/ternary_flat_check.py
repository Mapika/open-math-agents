"""Faster alternative complete certificate using the published quinary flats proof."""

from argparse import ArgumentParser
from collections import Counter
from functools import partial
from hashlib import sha256
from math import gcd
from multiprocessing import Pool
from pathlib import Path
from subprocess import check_call, check_output
from sys import executable
from tempfile import TemporaryDirectory

from phase_descent import from_row
from prime_cofactor import exact_inputs
from three_seven import write

SOURCE = Path(__file__).resolve().parent
QUINARY_SHA = "a1733e7a054c93857bb372383e6c8cf9b54e5193480c81cc994cfb6cb947c8b3"


def specialized_source():
    """Specialize the checked integer rank and torsion code before compiling."""
    raw = (SOURCE / "auxiliary_flats.cpp").read_bytes()
    assert sha256(raw).hexdigest() == QUINARY_SHA
    original = raw.decode()
    replacements = {
        "constexpr int Q = QUINARY_ORDER, DQ = Q / 5;": "constexpr int Q = TERNARY_ORDER, DQ = Q / 3;",
        "const int low = 11;": "const int low = 47;",
        "(Q == 5 || Q == 25)": "(Q == 3 || Q == 9 || Q == 27)",
    }
    for expected, replacement in replacements.items():
        assert original.count(expected) == 1
        original = original.replace(expected, replacement)
    return original


def flat_row(work, case):
    q, index, y = case
    equations, _ = from_row(q, y)
    content = gcd(*(sum(c for _, c in f) for f in equations))
    if content:
        assert content in (27, 54, 216, 864) and q == 3
        return (q, "augmentation")

    lines = check_output(
        [work / f"flat{q}", str(index), work / f"rows{q}", work / "terms"], text=True
    ).splitlines()
    # Every aborted/undecided/surviving leaf causes a nonzero exit. A prime
    # on this line is an unresolved nonsaturated rank-at-most-three branch.
    assert lines[-1] == "remaining", (q, index, lines[-1])
    return (q, "flats")


def main(jobs, mode):
    if mode in ("all", "small"):
        check_call(
            [
                executable,
                str(SOURCE / "prime_cofactor.py"),
                "--lo",
                "11",
                "--hi",
                "43",
                "-j",
                str(jobs),
            ]
        )
    if mode == "small":
        return
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        sets = exact_inputs(SOURCE, work)
        source = work / "ternary_flats.cpp"
        source.write_text(specialized_source())
        cases = []
        for q, rows in sets.items():
            check_call(
                [
                    "c++",
                    "-O3",
                    "-std=c++17",
                    f"-DTERNARY_ORDER={q}",
                    str(source),
                    "-o",
                    str(work / f"flat{q}"),
                ]
            )
            write(work / f"rows{q}", rows)
            cases.extend((q, i, y) for i, y in enumerate(rows))
        with Pool(jobs) as pool:
            counts = Counter(
                pool.imap_unordered(partial(flat_row, work), cases, chunksize=1)
            )
        assert counts == {
            (3, "augmentation"): 5,
            (3, "flats"): 8,
            (9, "flats"): 54,
            (27, "flats"): 519,
        }
        print(sorted(counts.items()), flush=True)
        print("All auxiliary primes from 47 to 337 excluded.", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("-j", type=int, default=1)
    parser.add_argument("--mode", choices=["all", "small", "flats"], default="all")
    args = parser.parse_args()
    assert __debug__ and args.j >= 1
    main(args.j, args.mode)
