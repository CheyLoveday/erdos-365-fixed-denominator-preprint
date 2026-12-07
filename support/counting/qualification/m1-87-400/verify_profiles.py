"""Verify finite rectangle and order-six jet certificates using the standard library."""
import csv
from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
TARGET, CAP = Q(87, 400), Q(1409, 10000)
WINDOW, DELTA, MESH_FLOOR = Q(4087, 20000), Q(2039, 100000), Q(4667, 25000)
DEGREES = {(3, 2): 8, (3, 3): 10, (4, 2): 10, (4, 3): 12, (5, 2): 11, (5, 3): 13}
BAND = Q(627, 2000), Q(71, 200)
HEADER = ("payment", "r", "q", "left", "right", "a", "c")


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def mesh(psi):
    return Q(9, 8) * psi * (1 - Q(3, 2) * psi)


def profile_keys():
    """Closed intervals from the proof, with endpoints duplicated at transitions."""
    for r, q in DEGREES:
        archive_end = 926 if r == 3 else 784
        for i in range(510, archive_end):
            payment = "height" if (r, q) == (3, 2) and 627 <= i < 710 else "proper"
            yield payment, r, q, Q(i, 2000), Q(i + 1, 2000)
        if r >= 4:
            yield "supplement", r, q, Q(49, 125), Q(197, 500)


def rank(rows, width):
    basis = {}
    for row in rows:
        row = list(map(Q, row))
        for j in range(width):
            if not row[j]:
                continue
            if j not in basis:
                basis[j] = [v / row[j] for v in row]
                break
            row = [v - row[j] * b for v, b in zip(row, basis[j])]
    return len(basis)


def check_jets():
    for (r, q), cutoff in {(2, 3): 8, **DEGREES}.items():
        columns = list(product(range(r + 1), range(q + 1)))
        rows = ([comb(j, b) * comb(2 * i + 3 * (j - b), a) if j >= b else 0
                 for i, j in columns]
                for b in range(cutoff // 6 + 1) for a in range(cutoff - 6 * b + 1))
        require(rank(rows, len(columns)) == len(columns), ("jet rank", r, q))


def rectangle_bound(key, a, c):
    payment, r, q, left, right = key
    require(0 <= a <= 120 and 0 <= c <= 120, ("rectangle range", key))
    proper = a < r or c < q
    require(proper == (payment != "height"), ("rectangle type", key))
    shifts = 0 if proper else (a - r + 1) * (c - q + 1)
    h = (a + 1) * (c + 1) - shifts
    pairs = comb(h, 2)
    require(pairs > 0, ("empty determinant", key))
    low = min(mesh(left), mesh(right))
    high = Q(3, 16) if left <= Q(1, 3) <= right else max(mesh(left), mesh(right))
    omega = min(1, 6 * low)
    weights = sorted(i * low + j * omega for i in range(DEGREES[r, q]) for j in range(h))
    clearing = h * max(a * edge + c * (1 - Q(3, 2) * edge) for edge in (left, right)) / 2
    net = clearing - sum(weights[:h])
    if proper:
        bound = high + max(0, net / pairs)
        require(bound < TARGET, ("proper bound", key, bound))
        return bound, None, low
    height = (net - (TARGET - high - Q(1, 10_000_000)) * pairs) / shifts
    top8 = high + max(0, ((right + max(0, height)) / 2 - low) / 2)
    require(low > MESH_FLOOR and height < CAP and top8 < TARGET, (key, height, top8))
    return height, top8, low


def read_profiles(path):
    with path.open(newline="") as handle:
        reader = csv.reader(handle)
        require(tuple(next(reader)) == HEADER, "rectangle CSV header")
        for payment, r, q, left, right, a, c in reader:
            yield (payment, int(r), int(q), Q(left), Q(right)), int(a), int(c)


def check_profiles(records):
    expected = set(profile_keys())
    values = {}
    for key, a, c in records:
        require(key in expected and key not in values, ("unexpected or duplicate cell", key))
        values[key] = rectangle_bound(key, a, c)
    require(values.keys() == expected, ("missing profile cell", sorted(expected - values.keys())))
    return values


def check_windows():
    saving = min(j + WINDOW * (comb(8 - j, 2) + comb(j, 2)) for j in range(5))
    require(Q(9, 8) - Q(27, 8) * BAND[1] + Q(6, 28) > 0, "short-window derivative")
    short = max(Q(3, 16), mesh(BAND[1]) + (4 + 6 * BAND[1] - saving) / 28)
    shared = Q(333, 1400) - DELTA
    require(max(short, shared) < TARGET, ("window payments", short, shared))
    return short, shared


def main():
    check_jets()
    values = check_profiles(read_profiles(HERE / "PROFILE_RECTANGLES.csv"))
    for shape in DEGREES:
        rows = [v[0] for k, v in values.items() if k[0] == "proper" and k[1:3] == shape]
        print("proper", shape, len(rows), max(rows))
    for key, value in values.items():
        if key[0] == "supplement":
            print("supplement", key[1:], value[0], "margin", TARGET - value[0])
    heights = [v for k, v in values.items() if k[0] == "height"]
    print("height", len(heights), max(v[0] for v in heights), "min mesh", min(v[2] for v in heights))
    print("top 8", max(v[1] for v in heights), "windows", *check_windows())


if __name__ == "__main__":
    main()
