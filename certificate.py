"""Full labelled-graph certificates for the three exceptional ballot graphs.

Run with Python 3.10+ (standard library). No floating point or CAS.
The printed pivots are counted, not approximated. See the proof for the
rank-two family and for the induction beyond these three finite cases.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def vertices(a, r):
    for x in combinations(range(a + 2*r - 2), r):
        # The (j+1)-st smallest selected slot lies in the j-th prefix.
        if all(t < a + 2*j for j, t in enumerate(x)):
            yield frozenset(x)


def h(a, r, x):
    if min(x) >= a-2:
        return a-2
    first = next(j for j in range(r)
                 if sum(t < a+2*j for t in x) == j+1)
    return a-1+first


def matrix(a, r, y):
    xs = list(vertices(a, r))
    w = len(xs)
    n = a+2*r-2
    check(w == comb(n, r)-comb(n, r-2), "vertex count")
    tau = a+r-1
    # v = a(h - mean h), m/d = a^2 C y
    v = [a*h(a, r, x) - (a-2)*(a+r) for x in xs]
    check(sum(v) == 0, "centering")
    c = Q((a-2)**2*(a+r)*r, tau)*y
    m, d = c.numerator, c.denominator
    rows = []
    for i, x in enumerate(xs):
        row = [-int(len(x ^ z) == 2) for z in xs]
        row[i] = -sum(row) - tau
        rows.append([m*(w*entry+tau)-d*v[i]*v[j]
                     for j, entry in enumerate(row)])
    check(all(sum(row) == 0 for row in rows), "constant kernel")
    check(all(rows[i][j] == rows[j][i] for i in range(w)
              for j in range(i)), "symmetry")
    return rows


def inertia(rows):
    # Schur complement times a positive pivot. Only the upper triangle
    # is used. Bareiss division by the previous pivot is exact.
    M = [row[:] for row in rows]
    pos = null = 0
    previous = 1
    for i, row in enumerate(M):
        p = row[i]
        check(p >= 0, "negative pivot at " + str(i))
        if not p:
            check(not any(row[i+1:]), "nonzero residual at zero pivot")
            null += 1
            continue
        pos += 1
        for j in range(i+1, len(M)):
            target = M[j]
            for k in range(j, len(M)):
                target[k], rem = divmod(p*target[k]-row[j]*row[k], previous)
                check(not rem, "non-exact division")
        previous = p
    return pos, null


CASES = [(3, 3, Q(3), (26, 2)), (4, 3, Q(8, 9), (46, 2)),
         (4, 4, Q(561, 1000), (163, 2))]


if __name__ == "__main__":
    for a, r, y, expected in CASES:
        rows = matrix(a, r, y)
        counts = inertia(rows)
        print(f"a={a} r={r} y={y} W={len(rows)} "
              f"positive={counts[0]} null={counts[1]} negative=0")
        check(counts == expected, "unexpected inertia")
    print("All three full labelled matrices are positive semidefinite.")

