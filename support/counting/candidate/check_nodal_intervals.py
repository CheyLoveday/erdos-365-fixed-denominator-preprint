"""Exact controls for the E365 nodal-interval argument. Run from the repository root."""

from fractions import Fraction as Q
from math import comb, prod

from check_interval_occupancy import RHO, compositions, determinant, mesh


M_MAX = Q(3, 16)
M_MIN = Q(3, 20)
ROUNDING = Q(1, 1000)
HEIGHT_CREDIT = Q(3, 25)
SAVING = Q(1, 25)
PRIME_SLACK = Q(1, 1000000)


def height_cap(m):
    return (ROUNDING + m * m / (1 + m)) / HEIGHT_CREDIT


def contact_coefficients():
    tail = (1, 8, 1)
    cusp = [sum((-1)**(8-j) * comb(8, j) * tail[k-j]
                for j in range(9) if 0 <= k-j < 3) for k in range(11)]
    assert cusp == [1, 0, -35, 160, -350, 448, -350, 160, -35, 0, 1]
    return {(i, j): cusp[2*i + 3*j] for i in range(3) for j in range(3)}


def jet(i, j, angular, normal):
    if normal > j:
        return 0
    return comb(j, normal) * comb(2*i + 3*(j-normal), angular)


def evaluate_jet(coeff, angular, normal):
    return sum(c * jet(i, j, angular, normal) for (i, j), c in coeff.items())


def matrix_rank(rows):
    rows = [list(map(Q, row)) for row in rows]
    rank = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        lead = rows[rank][col]
        for row in rows[rank+1:]:
            scale = row[col] / lead
            for j in range(col, len(row)):
                row[j] -= scale * rows[rank][j]
        rank += 1
    return rank


def multiply_poly(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] += a*b
    return result


def trim_poly(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def squarefree_mod(poly, prime):
    first = trim_poly([c % prime for c in poly])
    second = trim_poly([i * first[i] % prime for i in range(1, len(first))])
    while second:
        remainder = first.copy()
        while len(remainder) >= len(second):
            offset = len(remainder) - len(second)
            scale = remainder[-1] * pow(second[-1], -1, prime) % prime
            for j, coefficient in enumerate(second):
                remainder[offset+j] = (remainder[offset+j] - scale*coefficient) % prime
            trim_poly(remainder)
        first, second = second, remainder
    return len(first) == 1


def check_contact():
    star = contact_coefficients()
    assert all(evaluate_jet(star, i, 0) == 0 for i in range(8))
    assert evaluate_jet(star, 8, 0) == 10
    assert (evaluate_jet(star, 0, 1), evaluate_jet(star, 1, 1),
            evaluate_jet(star, 0, 2)) == (0, -900, -384)
    keys = [(i, j) for i in range(3) for j in range(4)]
    triple = {(i, j): star.get((i, j-1), 0) - star.get((i, j), 0) for i, j in keys}
    conditions = [(i, 0) for i in range(9)] + [(0, 1), (1, 1)]
    assert all(evaluate_jet(triple, i, j) == 0 for i, j in conditions)
    assert matrix_rank([[jet(i, j, h, k) for i, j in keys] for h, k in conditions]) == 11
    assert evaluate_jet(triple, 9, 0) == 30 and evaluate_jet(triple, 0, 2) == 0
    assert [evaluate_jet(triple, 3-j, j) for j in range(4)] == [0, -2700, -2052, -384]

    # The nearby integral family N(T-1)F_*+1 for N = 1 (mod 11).
    triple[0, 0] += 1
    constant, linear, quadratic = [[triple[i, j] for j in range(4)] for i in range(3)]
    disc = [b - 4*ac for b, ac in zip(multiply_poly(linear, linear),
                                        multiply_poly(constant, quadratic))]
    assert len(disc) == 7 and disc[-1] % 11 and squarefree_mod(disc, 11)


def check_laurent_minor():
    # Both the negative Laurent mode and the short width contribute in this example.
    for base in (3, 11, 101):
        nodes = [1 + Q(j, base) for j in range(4)]
        rows = [[1/(base**2 * z), 1, z/base, (z/base)**2] for z in nodes]
        assert determinant(rows) == Q(12, base**11) / prod(nodes)
    for positive, negative in ((1, 2), (2, 5), (3, 3), (17, 4)):
        costs = sorted([0] + [n*b for b in (positive, negative) for n in range(1, 25)])
        harmonic = Q(positive * negative, positive + negative)
        assert all(cost >= j * harmonic for j, cost in enumerate(costs[:25]))


def check_profile_and_rectangle():
    assert min(mesh(Q(51, 200)), mesh(Q(463, 1000))) > M_MIN
    assert mesh(Q(1, 3)) == M_MAX and mesh(Q(2, 5)) - SAVING == Q(7, 50)
    assert height_cap(M_MAX) < Q(256, 1000)
    # m-SAVING-height_cap(m)/2 is concave, so the two endpoints suffice.
    assert all(height_cap(m)/2 < m-SAVING for m in (M_MIN, M_MAX))

    k = 10000
    h = 10*k
    pairs = comb(h, 2)
    shifts = (3*k-1)*(2*k-1)
    loss = Q(k*h, pairs) - RHO + PRIME_SLACK + max(0, HEIGHT_CREDIT-Q(shifts, pairs))
    assert loss < ROUNDING
    assert Q(1, 6) + M_MAX**2/(1+M_MAX) == Q(179, 912) < RHO
    # Replace the old short-window exponent 939/4000 by 1/4 in the nonzero branch.
    window = max(M_MAX, Q(5377, 27000) - Q(2, 3)*(Q(1, 4)-Q(939, 4000)))
    assert min(j + Q(1, 4)*(comb(6-j, 2)+comb(j, 2)) for j in range(4)) == Q(7, 2)
    assert window < Q(179, 912)
    return loss, window


def normalized_caps(pattern, kappa, c, reciprocal, low_repeat_height):
    caps = [c] * len(pattern)
    for i, e in enumerate(pattern):
        if e >= 4 and pattern != (4, 4):
            divisor = e*(e-1) if low_repeat_height else e
            caps[i] = min(caps[i], reciprocal*(SAVING + 2*kappa/divisor))
        for j, other in enumerate(pattern[:i]):
            if min(e, other) >= 3:
                caps[i] = min(caps[i], reciprocal * kappa/min(e, other))
    return caps


def capacity_and_cost(pattern, caps):
    remaining, cost, prefix = Q(1), Q(0), 0
    capacity = Q(0)
    cap = caps[0]
    for multiplicity, cap_here in zip(pattern, caps):
        cap = min(cap, cap_here)
        weight = cap * multiplicity
        capacity += weight
        mass = min(weight, remaining)
        cost += prefix * mass
        remaining -= mass
        prefix += multiplicity
    return capacity, cost


def certify_eight_roots():
    # Both c and min(1,c/m) increase with m (the latter can be constant).
    patterns = compositions(8)
    assert len(patterns) == 128
    counts = [0, 0]
    least_margin = None
    for step in range(256):
        lower, upper = Q(step, 1000), Q(step+1, 1000)
        c = M_MAX + ROUNDING - HEIGHT_CREDIT*lower
        reciprocal = min(Q(1), c/M_MAX)
        for low_repeat_height, pair_factor in ((False, 8), (True, 9)):
            budget = pair_factor * upper * reciprocal
            for pattern in patterns:
                caps = normalized_caps(pattern, upper, c, reciprocal, low_repeat_height)
                capacity, cost = capacity_and_cost(pattern, caps)
                # With insufficient capacity the filled mass also lower-bounds
                # the cost of any putative unit-mass solution, which cannot exist.
                margin = max(1 - capacity, cost - budget)
                assert margin > 0, (step, pattern, low_repeat_height, capacity, cost, budget)
                least_margin = margin if least_margin is None else min(least_margin, margin)
                counts[capacity >= 1] += 1
    assert counts == [25741, 39795] and sum(counts) == 256 * 128 * 2
    assert least_margin == Q(95467, 1875000)
    return counts, least_margin


def tilt_degree(r, q, order=6):
    """First weight at which the complete Taylor-jet map has trivial kernel."""
    cols = [(i, j) for i in range(r+1) for j in range(q+1)]
    rows = []
    for weight in range(2*r + (3+order)*q + 1):
        rows.extend([jet(i, j, weight-order*b, b) for i, j in cols]
                    for b in range(min(q, weight//order)+1))
        if len(rows) >= len(cols) and matrix_rank(rows) == len(cols):
            return weight
    raise AssertionError((r, q))


def tilt_threshold(r, q, degree, psi):
    m = mesh(psi)
    clearing = min(psi/q, (1-Q(3, 2)*psi)/r)
    return max(m, m + clearing - min(Q(1), 6*m)/degree)


def tilt_envelope(r, q, degree):
    left, right = Q(51, 200), (Q(463, 1000) if r <= 3 else Q(197, 500))
    breaks = {left, right}
    for value in (Q(2, 9), Q(4, 9), Q(2*q, 2*r+3*q)):
        if left < value < right:
            breaks.add(value)
    points = set(breaks)
    if left <= Q(1, 3) <= right:
        points.add(Q(1, 3))
    ordered = sorted(breaks)
    for start, end in zip(ordered, ordered[1:]):
        middle = (start+end)/2
        multiplier = 1 - Q(6, degree) if 6*mesh(middle) < 1 else 1
        slope = Q(1, q) if middle < Q(2*q, 2*r+3*q) else -Q(3, 2*r)
        quadratic = -Q(27, 16)*multiplier
        linear = Q(9, 8)*multiplier + slope
        if quadratic:
            vertex = -linear/(2*quadratic)
            if start < vertex < end:
                points.add(vertex)
    return max((tilt_threshold(r, q, degree, t), t) for t in points)


def check_tilts():
    shapes = {(2, 2): 7, (2, 3): 8, (3, 2): 8, (3, 3): 10,
              (4, 2): 10, (4, 3): 12, (5, 2): 11, (5, 3): 13}
    for (r, q), degree in shapes.items():
        assert tilt_degree(r, q) == degree
    expected = {(2, 2): Q(83, 350), (2, 3): Q(131, 676), (3, 2): Q(11, 48),
                (3, 3): Q(16, 75), (4, 2): Q(111, 490), (4, 3): Q(767, 3468),
                (5, 2): Q(1476543, 7040000), (5, 3): Q(2021, 9386)}
    for shape, degree in shapes.items():
        assert tilt_envelope(*shape, degree)[0] == expected[shape]
    full, where = tilt_envelope(2, 3, 8)
    assert where == Q(6, 13) and full < Q(97, 500) < RHO
    assert tilt_threshold(3, 2, 8, Q(2, 5)) == Q(113, 600) < RHO
    assert tilt_threshold(3, 3, 10, Q(2, 5)) == Q(16, 75) > Q(1, 5)

    # Explicit repeated-tangent limit in (3,3) saturates the sixth-order tilt.
    bilinear = {(0, 0): -1, (1, 0): 5, (0, 1): -5, (1, 1): 1}
    product = {}
    for (i, j), c in contact_coefficients().items():
        for (k, d), b in bilinear.items():
            key = (i+k, j+d)
            product[key] = product.get(key, 0) + c*b
    assert all(evaluate_jet(product, a, b) == 0
               for b in range(4) for a in range(max(0, 10-6*b)))
    assert evaluate_jet(product, 4, 1) != 0 and evaluate_jet(product, 11, 0) != 0
    assert all(evaluate_jet(product, i, 0) == 0 for i in range(11))
    return full, where


if __name__ == '__main__':
    check_contact()
    check_laurent_minor()
    tilt_bound, tilt_profile = check_tilts()
    finite_loss, window = check_profile_and_rectangle()
    counts, margin = certify_eight_roots()
    print('Nodal and triple jets, rank, squarefree reduction and Laurent controls passed.')
    print('Finite rectangle loss and short-window bound:', finite_loss, window)
    print('Capacity exclusions and remaining cost exclusions:', *counts)
    print('Minimum disjunction margin:', margin)
    print('Full (2,3) tilted envelope and maximizing profile:', tilt_bound, tilt_profile)
