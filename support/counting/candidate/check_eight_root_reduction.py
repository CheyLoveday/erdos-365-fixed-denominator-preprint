"""Exact checks for the seven-sheet reduction and eight-root constraints."""

from fractions import Fraction as F
from math import prod

from check_multisheet_integration import (
    NORMAL_LOSS,
    PRIME_SLACK,
    RHO,
    SHEET_RADIUS_EXPONENT,
    TARGET,
    at,
    check_contact_models,
    height_polynomial,
    mesh,
    uniform_height,
)


POWERS = {2 * i + 3 * j: j for i in range(3) for j in range(3)}
SHRUNK_RADIUS_EXPONENT = F(9, 100000)


def denominators(knots):
    return {a: prod(a - b for b in knots if a != b) for a in knots}


def check_jet_and_quadratic():
    basis = denominators(POWERS)
    assert sum(F(j, basis[e]) for e, j in POWERS.items()) == 0
    assert sum(F(e * j, basis[e]) for e, j in POWERS.items()) == -F(1, 448)
    check_contact_models()

    half = sorted(e for e in POWERS if e <= 5)
    squares = [(e - 5) ** 2 for e in half]
    differences = denominators(squares)
    weights = tuple(F(basis[e] * basis[10 - e], 36 * differences[u])
                    for e, u in zip(half, squares))
    assert weights == (22400, -640, 140, -64, 25)
    assert all(sum(F(u ** j, differences[u]) for u in squares) == 0 for j in range(4))
    assert sum(F(u ** 4, differences[u]) for u in squares) == 1


def multiply(a, b):
    product = [0] * (len(a) + len(b) - 1)
    for i, first in enumerate(a):
        for j, second in enumerate(b):
            product[i + j] += first * second
    return product


def check_divisibility_controls():
    # (w-2)^2 (2w-1)^2 (w^2+5w+1), with an essential correction at 2.
    p = multiply(multiply([4, -4, 1], [1, -4, 4]), [1, 5, 1])
    assert p[1] == p[-2] == 0 and p[0] * p[-1] == 16
    # The quadratic discriminant is 21 and the three resultants are 3, 15, 15.
    weighted_discriminant = 21 * 3 ** 8 * 15 ** 8
    assert weighted_discriminant % 2 == 1
    correction = 60 ** 12  # lcm(1,...,6)^(2*6)
    assert correction * weighted_discriminant % 16 == 0

    # Removing the coefficient gaps allows a failure at the large prime 11.
    p = multiply([-11, 1], [1, -2, 1])
    assert p[1] != 0 and p[-2] != 0 and abs(p[0] * p[-1]) == 11
    assert (6 ** 6 * 10 ** 4) % 11 != 0


def check_frontier():
    gradient_exponent = F(199, 1000) - F(1, 5) + F(3, 25) * F(57, 500)
    assert 0 < SHEET_RADIUS_EXPONENT < SHRUNK_RADIUS_EXPONENT < gradient_exponent
    assert 10 * SHRUNK_RADIUS_EXPONENT < NORMAL_LOSS

    uniform_height(8, ((F(13, 25), 0, 0),))
    balance = F(2, 5)
    balanced_cap = at(height_polynomial(10000, 10000, 8, RHO), balance)
    assert balanced_cap < F(558, 1250)
    assert 28 * F(16, 125) > 8 * balanced_cap
    assert 4 - 10 * F(1, 25) > 8 * balanced_cap
    assert 28 * F(149, 1000) > 8 * F(13, 25)

    # The previous tuple passes the old pair bound and fails both new tests.
    old_proximity, old_height = F(13, 100), F(41, 100)
    assert 8 * old_proximity > 1 and 28 * old_proximity < 9 * old_height
    assert 7 * old_proximity < 1 and 28 * old_proximity > 8 * old_height

    height = F(43, 100)
    assert height < at(height_polynomial(10000, 10000, 8, TARGET), balance)

    # Only the coefficient quadric excludes this tuple among the two new cuts.
    different = tuple(F(e, 1000) for e in (178, 171, 161, 150, 120, 110, 110, 100))
    assert sum(different[:7]) == 1
    assert sum(i * t for i, t in enumerate(different)) < 8 * height
    assert sum(different[4:]) > height and different[3] > different[4]

    # The ordered exponent tuple below still survives the retained inequalities.
    roots = tuple(F(e, 1000) for e in (175, 170, 165, 154, 138, 113, 85, 80))
    assert all(mesh(balance) > t > SHEET_RADIUS_EXPONENT for t in roots)
    assert sum(roots[:7]) == 1 and sum(roots) == 1 + roots[-1]
    assert roots[-1] > -F(1, 1000) + F(3, 25) * height
    assert roots[-1] < F(41, 100)
    for j in range(1, 5):
        assert sum(roots[j:]) > 1 - F(6 * j, 25)
    pair_cost = sum(i * t for i, t in enumerate(roots))
    assert pair_cost == F(3149, 1000) < 8 * height
    assert sum(roots[4:]) == F(416, 1000) < height

    # Even crediting the first-normal-derivative improvement, the limiting
    # rectangle height estimate is too large for each smaller positive degree.
    prime_exponent = TARGET - mesh(balance) - PRIME_SLACK
    for sheets in range(1, 8):
        radius = roots[sheets]
        loss = sum(min(t, radius) for t in roots[:7])
        limiting_height = F(8, 5) - 8 * (prime_exponent + (1 - loss) / sheets)
        assert limiting_height > height
    print("Balanced eight-sheet ceiling:", balanced_cap, float(balanced_cap))
    print("Remaining scalar tuple pair cost and four-root mass:", pair_cost, sum(roots[4:]))


if __name__ == "__main__":
    check_jet_and_quadratic()
    check_divisibility_controls()
    check_frontier()
    print("Exact contact, divisibility controls and exponent checks passed.")
