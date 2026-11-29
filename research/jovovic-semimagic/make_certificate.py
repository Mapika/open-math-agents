"""Generate candidate free-monoid pieces. The verifier checks them independently."""
import json

import islpy as isl
from PyNormaliz import Cone

from verify import DIM, chambers


def pieces(cell):
    rows = {"equations": [], "inequalities": [[0] * DIM + [1]]}
    for row in cell.get_constraints():
        v = [row.get_coefficient_val(isl.dim_type.set, j).to_python() for j in range(DIM)]
        v.append(row.get_constant_val().to_python())
        rows["equations" if row.is_equality() else "inequalities"].append(v)
    cone = Cone(**{k: v for k, v in rows.items() if v})
    sectors, rays = cone.StanleyDec()
    for indices, offsets in sectors:
        selected = [rays[i] for i in indices]
        directions = [row[:DIM] for row in selected if row[DIM] == 0]
        for bary in offsets:
            denom = len(offsets)
            coord = [sum(b * v for b, v in zip(bary, col)) for col in zip(*selected)]
            assert all(v % denom == 0 for v in coord)
            point = [v // denom for v in coord]
            if point[DIM] == 1:
                yield [point[:DIM], directions]
            elif point[DIM] == 0:
                for row in selected:
                    if row[DIM] == 1:
                        yield [[x + y for x, y in zip(point[:DIM], row[:DIM])], directions]


if __name__ == "__main__":
    data = [piece for cell in chambers() for piece in pieces(cell)]
    with open("pieces.json", "w") as output:
        json.dump(data, output, separators=(",", ":"))
        output.write("\n")
