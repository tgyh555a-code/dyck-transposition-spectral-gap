"""Reconstruct the integer witness in Data44.lean independently of the quotient solve."""
from fractions import Fraction
from math import lcm
from pathlib import Path
import re
from certificate import vertices, h


def reconstruct():
    xs = list(vertices(4, 4))

    def occupancy(x):
        return tuple(len(x.intersection({2*i, 2*i+1})) for i in range(5))

    cells = sorted({occupancy(x) for x in xs})
    ids = [cells.index(occupancy(x)) for x in xs]
    rows = {}
    for x, i in zip(xs, ids):
        row = [0] * len(cells)
        for y, j in zip(xs, ids):
            if len(x ^ y) == 2:
                row[i] += 1
                row[j] -= 1
        row[i] -= 7
        row.append(h(4, 4, x) - 4)
        if rows.setdefault(i, row) != row:
            raise ValueError("Inconsistent equations in occupancy class " + str(i))

    matrix = [list(map(Fraction, rows[i])) for i in range(len(cells))]
    for i in range(len(cells)):
        j = next(k for k in range(i, len(cells)) if matrix[k][i])
        matrix[i], matrix[j] = matrix[j], matrix[i]
        matrix[i] = [v / matrix[i][i] for v in matrix[i]]
        for k, row in enumerate(matrix):
            if k != i:
                matrix[k] = [v - row[i]*w for v, w in zip(row, matrix[i])]
    denom = lcm(*(row[-1].denominator for row in matrix))
    values = [int(matrix[i][-1] * denom) for i in ids]
    return denom, values


if __name__ == "__main__":
    base = Path(__file__).resolve().parent
    source = base / "Data44.lean"
    if not source.exists():
        source = base.parent / "lean" / "Data44.lean"
    text = source.read_text(encoding="utf-8")
    denom, values = reconstruct()
    raw = text.split("def value44", 1)[1].split("[", 1)[1].split("]", 1)[0]
    expected = [int(v.strip()) for v in raw.split(",")]
    literal = int(re.search(r"def denominator44 .* := (\d+)", text).group(1))
    if (denom, values) != (literal, expected) or sum(values) != 0:
        raise ValueError("Certificate mismatch")
    print(f"Data44.lean matches all {len(values)} integer entries, denominator {denom}, zero sum.")
