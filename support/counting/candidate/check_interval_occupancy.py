"""Exact finite inequalities used in interval-occupancy-v1.md."""

from fractions import Fraction
from functools import cache
from heapq import heapify, heappop, heappush
from itertools import product
from math import comb, prod
from typing import NamedTuple


F = Fraction
RHO = F(792193, 3973536)
BASELINE = F(333, 1400)
SAVING = F(1, 25)
LOCAL_WIDTH = F(939, 4000)
LOW_HEIGHT = F(7, 50)
SEPARATION_SLACK = F(1, 10000)
SUPPORTS = ((0, 8), (0, 10), (2, 8), (2, 10))


class RootBudget(NamedTuple):
    height: Fraction = LOW_HEIGHT
    saving: Fraction = SAVING
    width: Fraction = LOCAL_WIDTH


ORIGINAL_BUDGET = RootBudget()


@cache
def compositions(degree):
    if degree == 0:
        return ((),)
    return tuple(
        (e,) + tail
        for e in range(1, degree + 1)
        for tail in compositions(degree - e)
    )


@cache
def partitions(indices):
    if not indices:
        return ((),)
    first, *rest = indices
    result = []
    for partition in partitions(tuple(rest)):
        result.append(((first,),) + partition)
        for j, group in enumerate(partition):
            result.append(partition[:j] + ((first,) + group,) + partition[j + 1:])
    return tuple(result)


def greedy_cost(multiplicities, caps):
    cap = max(caps)
    remaining = F(1)
    prefix = cost = 0
    for multiplicity, current_cap in zip(multiplicities, caps):
        cap = min(cap, current_cap)
        mass = min(remaining, multiplicity * cap)
        remaining -= mass
        cost += prefix * mass
        prefix += multiplicity
    return None if remaining else cost


def pair_budget(low, high, multiplicities, budget=ORIGINAL_BUDGET):
    degree = high - low
    minimum = min(multiplicities)
    shift = (degree - minimum) * (5 - high)
    shift += F(degree**2 - sum(e**2 for e in multiplicities), 2)
    return (degree - minimum) * budget.height + max(0, shift * budget.height / (high - 5))


def with_shared_center(caps, slots, multiplier, budget):
    result = caps.copy()
    for i in slots:
        result[i] = min(result[i], multiplier * budget.height + budget.saving)
    return result


def high_multiplicity_caps(high, multiplicities, double_groups, budget=ORIGINAL_BUDGET):
    multipliers = {
        3: F(2, 3),
        4: F(1, 2),
        5: F(2, 5),
        6: F(1, 3),
        7: F(1, 3) if high == 8 else F(2, 7),
        8: F(1, 3) if high == 8 else F(1, 4),
        9: F(2, 9),
        10: F(1, 5),
    }
    basic = [
        multipliers[e] * budget.height + budget.saving if e >= 3 else budget.width
        for e in multiplicities
    ]
    yield basic

    for e, expanded in ((3, F(1)), (4, F(3, 4))):
        slots = tuple(i for i, multiplicity in enumerate(multiplicities) if multiplicity == e)
        if len(slots) != 2:
            continue
        # The first slot is the nearer conjugate in the order of decreasing t.
        near, far = slots
        marked = basic.copy()
        marked[near] = expanded * budget.height + budget.saving
        marked[far] = min(marked[far], budget.height / e + SEPARATION_SLACK)
        if e == 3 and double_groups:
            double_group = min(double_groups, key=lambda group: group[0])
            if len(double_group) == 2:
                multiplier = F(3, 4)
            else:
                assert len(double_group) == 1
                multiplier = F(1, 2) if high == 10 else F(2, 3)
            yield with_shared_center(marked, double_group, multiplier, budget)
            yield with_shared_center(marked, slots, multiplier, budget)
        else:
            yield marked


def double_root_caps(high, double_groups, caps, budget=ORIGINAL_BUDGET):
    result = caps.copy()
    for group in double_groups:
        first, *others = group
        if not others:
            result[first] = min(result[first], budget.height + budget.saving)
            continue
        degree = len(group)
        skew = max(0, F(degree, 2 * (high - 5)) - F(1, 2))
        separation = (degree - 1) * (F(1, 2) + skew) * budget.height + SEPARATION_SLACK
        for j in others:
            result[j] = min(result[j], separation)

    quadratic_groups = [group for group in double_groups if len(group) == 2]
    if len(quadratic_groups) == 2:
        for group in quadratic_groups:
            yield with_shared_center(result, group, F(3, 4), budget)
    else:
        yield result


def certify_root_windows():
    gaps = []
    patterns = cases = 0
    less_than_one = 0
    for low, high in SUPPORTS:
        for multiplicities in compositions(high - low):
            patterns += 1
            budget = pair_budget(low, high, multiplicities)
            double_slots = tuple(i for i, e in enumerate(multiplicities) if e == 2)
            for groups in partitions(double_slots):
                for caps in high_multiplicity_caps(high, multiplicities, groups):
                    for case in double_root_caps(high, groups, caps):
                        cases += 1
                        cost = greedy_cost(multiplicities, case)
                        if cost is None:
                            less_than_one += 1
                        else:
                            gaps.append(cost - budget)
    assert patterns == 800
    assert min(gaps) == F(1, 250)
    return patterns, cases, less_than_one, min(gaps)


def mesh(psi):
    return F(9, 8) * psi * (1 - 3 * psi / 2)


def least_weight_sums(m, size):
    numerator, denominator = m.as_integer_ratio()
    queues = [(q * denominator, q) for q in range(1 + int((size - 1) * m))]
    heapify(queues)
    cumulative = [0]
    for _ in range(size):
        weight, q = heappop(queues)
        cumulative.append(cumulative[-1] + weight)
        heappush(queues, (weight + numerator, q))
    return [F(value, denominator) for value in cumulative]


def height_threshold(shape, rectangle, psi, kappa, weights):
    r, q = shape
    a, b = rectangle
    relations = (a - r + 1) * (b - q + 1)
    h = (a + 1) * (b + 1) - relations
    N = comb(h, 2)
    clearing = h * (a * psi + b * (1 - 3 * psi / 2)) / 2
    return mesh(psi) + (clearing - weights[h] - kappa * relations) / N


def certify_high_heights():
    worst = (F(0), ())
    for j in range(255, 463):
        left, right = F(j, 1000), F(j + 1, 1000)
        midpoint = (left + right) / 2
        m_derivative = max(abs(F(9, 8) - F(27, 8) * t) for t in (left, right))
        weights = least_weight_sums(mesh(midpoint), 81)
        for r, q in product(range(2, 6), range(2, 4)):
            if left >= F(197, 500) and r > 3:
                continue
            choices = []
            for a, b in product(range(r, 9), range(q, 9)):
                h = (a + 1) * (b + 1) - (a - r + 1) * (b - q + 1)
                slope = m_derivative + h * abs(a - F(3, 2) * b) / (2 * comb(h, 2))
                bound = height_threshold((r, q), (a, b), midpoint, 1, weights)
                choices.append((bound + slope * (right - left) / 2, a, b))
            bound, a, b = min(choices)
            worst = max(worst, (bound, (left, right, r, q, a, b)))
    assert worst[0] == F(382238669, 1920000000) < RHO
    return worst


def certify_balance():
    psi = F(2, 5)
    weights = least_weight_sums(mesh(psi), 36)
    choices = (
        ((2, 2), (5, 5), F(73, 100), F(1893, 9500)),
        ((2, 3), (4, 4), F(19, 25), F(851, 4275)),
        ((3, 2), (4, 4), F(19, 25), F(851, 4275)),
        ((3, 3), (4, 4), F(17, 25), F(299, 1500)),
    )
    for shape, rectangle, kappa, target in choices:
        assert height_threshold(shape, rectangle, psi, kappa, weights) == target < RHO
    return [(shape, kappa, target) for shape, _, kappa, target in choices]


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum(
        (-1) ** j * entry * determinant([row[:j] + row[j + 1:] for row in rows[1:]])
        for j, entry in enumerate(rows[0])
        if entry
    )


def certify_real_estimates():
    columns = list(product(range(3), repeat=2))
    jets = [[comb(2 * i + 3 * j, d) for i, j in columns] for d in range(7)]
    jets += [[j * comb(2 * i + 3 * (j - 1), d) if j else 0 for i, j in columns]
             for d in range(2)]
    assert abs(determinant(jets)) == 81000
    assert (1 + F(41, 100)) / 6 > LOCAL_WIDTH

    def graph_threshold(psi):
        height = min(3 + F(3, 2) * psi, 6 - 6 * psi)
        return mesh(psi) + (height - 1 - 10 * LOCAL_WIDTH) / 15

    graph_max = max(F(3, 16), graph_threshold(F(49, 135)), graph_threshold(F(2, 5)))
    assert graph_max == F(5377, 27000) < RHO
    assert BASELINE - SAVING < RHO

    for psi in (F(51, 200), F(463, 1000)):
        skew_limit = F(4, 5) * (F(1, 2) - psi / 4 - RHO)
        assert mesh(psi) - SAVING > F(23, 200)
        assert (1 - 3 * psi / 2) / 2 - skew_limit / 4 - SEPARATION_SLACK > F(23, 200)
    return graph_max


def certify_real_family():
    # Coefficients in the order of the cusp exponents 2 through 8.
    core = [1, -6, 15, -20, 15, -6, 1]
    perturbation = [-1, 5, -10, 10, -5, 1, 0]
    t_powers = [0, 1, 0, 1, 2, 1, 2]
    assert core == [(-1) ** (6 - j) * comb(6, j) for j in range(7)]
    assert perturbation == [(-1) ** (5 - j) * comb(5, j) for j in range(6)] + [0]
    assert sum(c * j for c, j in zip(core, t_powers)) == 0
    assert sum(c * j * (e - 3) for e, c, j in zip(range(2, 9), core, t_powers)) == 36
    assert sum(c * j for c, j in zip(perturbation, t_powers)) == 6
    assert 1 - 18 < 0 < 2**6 - 36
    assert F(21, 100) > F(1, 5)
    assert F(7, 50) < 2 * F(9, 125)
    assert F(21, 100) + 6 * F(9, 125) == F(321, 500) < F(73, 100)

    # Quartic discriminant of the perturbation. Its reduction is squarefree.
    # The primitive remainder sequence of D and D' ends in a nonzero constant.
    quartic = [25, 80, -90, 20, 1]
    first = [c % 7 for c in quartic]
    second = [(i * c) % 7 for i, c in enumerate(quartic) if i]
    while second:
        remainder = first.copy()
        while len(remainder) >= len(second):
            offset = len(remainder) - len(second)
            quotient = remainder[-1] * pow(second[-1], -1, 7) % 7
            for i, coefficient in enumerate(second):
                remainder[offset + i] = (remainder[offset + i] - quotient * coefficient) % 7
            while remainder and remainder[-1] == 0:
                remainder.pop()
        first, second = second, remainder
    assert len(first) == 1
    e, d, c, b, a = quartic
    invariant_i = 12 * a * e - 3 * b * d + c**2
    invariant_j = 72 * a * c * e + 9 * b * c * d - 27 * a * d**2 - 27 * b**2 * e - 2 * c**3
    assert ((-27 * invariant_i) % 7, (-27 * invariant_j) % 7) == (2, 6)
    assert prod((z**3 + 2 * z + 6) % 7 for z in range(7)) % 7


if __name__ == "__main__":
    print("Root patterns, caps, insufficient capacities and least gap:", certify_root_windows())
    print("All profiles, high-height maximum and worst case:", certify_high_heights())
    print("Exact balance, high-height cutoffs and thresholds:", certify_balance())
    print("Per-curve window threshold:", certify_real_estimates())
    certify_real_family()
    print("Real-family substitutions, exponent comparisons and reduction controls passed.")
