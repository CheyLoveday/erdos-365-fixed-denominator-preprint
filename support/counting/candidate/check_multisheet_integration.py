"""Exact inequalities for the reviewed finite-cover argument."""

from fractions import Fraction
from math import comb

from check_interval_occupancy import (
    BASELINE,
    LOCAL_WIDTH,
    RHO,
    SUPPORTS,
    RootBudget,
    compositions,
    double_root_caps,
    greedy_cost,
    high_multiplicity_caps,
    least_weight_sums,
    mesh,
    pair_budget,
    partitions,
)


F = Fraction
TARGET = F(19999, 100000)
PRIME_SLACK = F(1, 1000000)
NORMAL_LOSS = F(1, 1000)
SHEET_RADIUS_EXPONENT = F(1, 12000)
SIX_BOX_BUDGET = RootBudget(F(143, 1000), F(19, 500), F(117, 500))
SIX_BALANCE_BUDGET = RootBudget(F(57, 500), F(11, 200), LOCAL_WIDTH)
REGULAR_BUDGET = RootBudget(F(89, 1000), F(3, 50), LOCAL_WIDTH)
LEFT = F(51, 200)
RIGHT = F(463, 1000)
MESH_POLYNOMIAL = (F(0), F(9, 8), -F(27, 16))


def saving(rows, sheets, loss):
    quotient, remainder = divmod(rows, sheets)
    return (1 - loss) * (sheets * comb(quotient, 2) + remainder * quotient)


def minus(first, second):
    return tuple(x - y for x, y in zip(first, second))


def at(polynomial, psi):
    constant, linear, quadratic = polynomial
    return constant + linear * psi + quadratic * psi**2


def quadratic_max(polynomial, left, right):
    points = [left, right]
    _, linear, quadratic = polynomial
    if quadratic < 0:
        turning = -linear / (2 * quadratic)
        if left <= turning <= right:
            points.append(turning)
    return max(at(polynomial, psi) for psi in points)


def height_polynomial(a, b, sheets, target):
    rows = 2 * (a + b)
    shifts = (a - 1) * (b - 1)
    modulus = comb(rows, 2)
    const = F(rows * b, 2) - saving(rows, sheets, NORMAL_LOSS) - (target - PRIME_SLACK) * modulus
    linear = F(rows, 2) * (a - F(3, 2) * b)
    return (
        const / shifts,
        (linear + F(9, 8) * modulus) / shifts,
        -F(27, 16) * modulus / shifts,
    )


def uniform_height(sheets, upper_bounds):
    rectangles = {(2500 * i, 10000) for i in range(1, 33)}
    rectangles |= {(b, a) for a, b in rectangles}
    options = {
        (a, b): [minus(height_polynomial(a, b, sheets, TARGET), cap) for cap in upper_bounds]
        for a, b in rectangles
    }
    margins = []
    for j in range(255, 463):
        left, right = F(j, 1000), F(j + 1, 1000)
        worst, a, b = min(
            (max(quadratic_max(difference, left, right) for difference in differences), a, b)
            for (a, b), differences in options.items()
        )
        margins.append((worst, left, right, a, b))
    worst = max(margins)
    assert worst[0] < 0, worst
    return worst


def check_heights():
    assert 10 * SHEET_RADIUS_EXPONENT < NORMAL_LOSS
    assert TARGET < F(1, 5)
    assert TARGET - F(3, 16) > PRIME_SLACK

    rows, a, b = 1000, 300, 200
    assert rows == 2 * (a + b)
    for coarse, radius, loss in (
        (F(9, 50), F(1, 125), F(17, 200)),
        (F(3, 16), F(1, 250), F(1, 20)),
    ):
        assert 10 * radius < loss
        exponent_gap = (RHO - coarse - PRIME_SLACK) * comb(rows, 2)
        exponent_gap += saving(rows, 5, loss) - 100 * rows
        assert exponent_gap > 0

    six = height_polynomial(10000, 10000, 6, RHO)
    band_left, band_right = F(1999, 5000), F(219, 500)
    assert quadratic_max(six, band_left, RIGHT) < SIX_BALANCE_BUDGET.height
    assert quadratic_max(six, band_right, RIGHT) < 0
    assert mesh(band_right) - SIX_BALANCE_BUDGET.saving >= SIX_BALANCE_BUDGET.height
    assert F(1, 2) - F(3, 4) * band_right > F(3, 2) * SIX_BALANCE_BUDGET.height

    rows, shifts = 100000, 599950001
    regular_height = (10000 * rows - (RHO - F(1, 100) - PRIME_SLACK) * comb(rows, 2)) / shifts
    assert regular_height < REGULAR_BUDGET.height
    assert min(mesh(p) for p in (LEFT, RIGHT)) - REGULAR_BUDGET.saving > REGULAR_BUDGET.height
    assert F(1, 2) - F(3, 4) * RIGHT > F(3, 2) * REGULAR_BUDGET.height

    caps = (
        (SIX_BOX_BUDGET.height, 0, 0),
        (-SIX_BOX_BUDGET.saving, *MESH_POLYNOMIAL[1:]),
        (F(2, 5) + RHO / 5 - F(1, 10000), -F(7, 10), 0),
    )
    six_box = uniform_height(6, caps)
    assert six_box[0] == -F(149746150140131, 236213551417486500)
    seven_box = uniform_height(7, ((F(91, 250), 0, 0),))
    eight_box = uniform_height(8, ((F(13, 25), 0, 0),))
    assert 2 * F(91, 250) / 7 + SIX_BOX_BUDGET.saving < (1 - 3 * SHEET_RADIUS_EXPONENT) / 7
    assert 2 * F(91, 250) / 7 < min(mesh(p) for p in (LEFT, RIGHT)) - SIX_BOX_BUDGET.saving
    balanced = tuple(at(height_polynomial(10000, 10000, k, RHO), F(2, 5)) for k in (6, 7, 8))
    assert balanced[1] < F(38, 125) and balanced[2] < F(558, 1250)
    return six_box, seven_box, eight_box, balanced


def quartic_cases(budget, low, high, multiplicities, groups, caps, bound):
    group = next((slots for slots in groups if len(slots) == 4), None)
    if budget != SIX_BOX_BUDGET or (low, high) != (0, 10) or min(multiplicities) != 1 or group is None:
        yield caps, bound
        return
    narrowed = caps.copy()
    second = group[1]
    narrowed[second] = min(narrowed[second], F(1, 5))
    yield narrowed, bound

    max_skew = F(4, 3) * (F(3, 2) * budget.height - F(1, 5))
    budget_reduction = 2 * (F(1, 15) - max_skew)
    assert budget_reduction > 0
    yield caps, bound - budget_reduction


def check_root_budget(budget):
    gaps = []
    cases = empty = 0
    for low, high in SUPPORTS:
        for multiplicities in compositions(high - low):
            bound = pair_budget(low, high, multiplicities, budget)
            doubles = tuple(i for i, e in enumerate(multiplicities) if e == 2)
            for groups in partitions(doubles):
                for primary in high_multiplicity_caps(high, multiplicities, groups, budget):
                    for caps in double_root_caps(high, groups, primary, budget):
                        for variant, upper in quartic_cases(budget, low, high, multiplicities, groups, caps, bound):
                            cases += 1
                            cost = greedy_cost(multiplicities, variant)
                            if cost is None:
                                empty += 1
                            else:
                                gaps.append(cost - upper)
    assert min(gaps) > 0
    return cases, empty, min(gaps)


def check_windows():
    box_gap = check_root_budget(SIX_BOX_BUDGET)
    balance_gap = check_root_budget(SIX_BALANCE_BUDGET)
    regular_gap = check_root_budget(REGULAR_BUDGET)
    assert box_gap == (1833, 238, F(11, 1000))
    assert balance_gap == (1818, 328, F(149, 1000))
    assert regular_gap == (1818, 514, F(349, 1000))
    for budget, target in (
        (SIX_BOX_BUDGET, TARGET),
        (SIX_BALANCE_BUDGET, RHO),
        (REGULAR_BUDGET, RHO),
    ):
        assert BASELINE - budget.saving < target
        assert F(2113, 10800) + F(2, 3) * (F(6, 25) - budget.width) < target
    return box_gap, balance_gap, regular_gap


def proper_envelope(r, q, sheets, loss, left, right):
    lines = []
    for a, b in ((4096, q - 1), (r - 1, 4096)):
        h = (a + 1) * (b + 1)
        lines.append((F(b, h - 1) - saving(h, sheets, loss) / comb(h, 2),
                      (a - F(3, 2) * b) / (h - 1)))
    (c1, d1), (c2, d2) = lines
    crossing = (c2 - c1) / (d1 - d2)
    boundary = [left, right]
    if left <= crossing <= right:
        boundary.append(crossing)
    for _, slope in lines:
        vertex = (F(9, 8) + slope) / F(27, 8)
        if left <= vertex <= right:
            boundary.append(vertex)
    cost = max(mesh(psi) + max(F(0), min(c + d * psi for c, d in lines)) for psi in boundary)
    return max(F(3, 16), cost)


def check_proper():
    assert F(19, 50000) + F(1, 2000) < F(1, 500)
    other_shapes = {(2, 3): 8, (3, 2): 6, (3, 3): 8, (4, 2): 7,
                    (4, 3): 9, (5, 2): 9, (5, 3): 10}
    bounds = []
    for (r, q), sheets in other_shapes.items():
        right = RIGHT if r <= 3 else F(197, 500)
        bound = proper_envelope(r, q, sheets, F(1, 500), LEFT, right)
        assert bound < RHO
        bounds.append((r, q, sheets, bound))
    for left, right in ((LEFT, F(7, 25)), (F(453, 1000), RIGHT)):
        bound = proper_envelope(2, 2, 8, NORMAL_LOSS, left, right)
        assert bound < RHO
        bounds.append((2, 2, 8, bound))
    return bounds


def check_fifth_moment():
    rows = 20
    modulus = comb(rows, 2)
    angular_saving = least_weight_sums(F(99, 500), rows)[-1]
    assert angular_saving == F(13113, 500)
    envelope = ((30 - angular_saving) / modulus, F(9, 8) - F(5, modulus), -F(27, 16))
    bound = max(F(3, 16), quadratic_max(envelope, LEFT, F(197, 500)))
    assert bound == F(19366687, 97470000) < RHO
    return bound


def check_contact_models():
    weights = {2 * i + 3 * j: (i, j) for i in range(3) for j in range(3)}
    for order, tail, gradients in (
        (7, (1, 7), (135, -90)),
        (8, (1, 8, 1), (0, 0)),
    ):
        power = [(-1) ** (order - j) * comb(order, j) for j in range(order + 1)]
        coefficients = [
            sum(value * tail[k - j] for j, value in enumerate(power) if 0 <= k - j < len(tail))
            for k in range(len(power) + len(tail) - 1)
        ]
        assert all(e in weights or not c for e, c in enumerate(coefficients))
        assert tuple(sum(ij[i] * coefficients[e] for e, ij in weights.items() if e < len(coefficients))
                     for i in range(2)) == gradients


if __name__ == "__main__":
    six, seven, eight, balance = check_heights()
    print("Six-, seven-, and eight-sheet box height margins:", six, seven, eight)
    print("Six-, seven-, and eight-sheet height thresholds at balance:", [float(v) for v in balance])
    print("Root cases, insufficient capacities and positive cost gaps:", check_windows())
    print("Proper-rectangle thresholds:", [(r, q, k, float(w)) for r, q, k, w in check_proper()])
    print("Fifth angular moment threshold for first degree five:", check_fifth_moment())
    check_contact_models()
    print("Exact contact models and arithmetic budgets passed.")
