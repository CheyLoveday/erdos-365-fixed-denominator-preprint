"""Exercise certificate failures and source-level adverse examples."""
import json
from fractions import Fraction as Q
from math import gcd, isqrt, prod

from verify_profiles import HERE, check_profiles, read_profiles, require
from verify_roots import ARCHIVE, BINDINGS, check_roots, digest, read_bindings


def rejects(label, operation, marker):
    try:
        operation()
    except ValueError as error:
        require(marker in str(error), (label, error))
    else:
        raise ValueError(f"accepted adverse control: {label}")
    print("rejected:", label)


def finite_controls():
    profiles = list(read_profiles(HERE / "PROFILE_RECTANGLES.csv"))
    rejects("missing supplementary profile cell", lambda: check_profiles(
        [row for row in profiles if row[0][:3] != ("supplement", 4, 2)]),
        "missing profile cell")
    data = json.loads((ARCHIVE / "root_duals.json").read_text())
    bindings = read_bindings(BINDINGS)
    rejects("missing root case", lambda: check_roots(data, bindings[1:]), "missing root case")
    misbound = [(bindings[0][0], *bindings[1][1:])] + bindings[1:]
    rejects("misbound root case", lambda: check_roots(data, misbound), "misbound root dual")
    i, _ = data[0]["y"][0]
    corrupted = [{**data[0], "y": [[i, "-1"], *data[0]["y"][1:]]}, *data[1:]]
    rebound = [(bindings[0][0], bindings[0][1], digest(corrupted[0])), *bindings[1:]]
    rejects("negative dual despite matching digest", lambda: check_roots(corrupted, rebound),
            "bad dual weight")
    fake = [(key, "0", digest(data[0])) if position == "exception" else (key, position, sha)
            for key, position, sha in bindings]
    rejects("ordinary dual assigned to pure cube", lambda: check_roots(data, fake), "exception misbound")


def proof_controls():
    for (b, d, u, v), sign in [((2, 1, 1, 3), 1), ((1, 2, 3, 1), -1)]:
        s, t = Q(b, d), Q(v, u)
        require(t**2 - s**3 == Q(sign, d**3 * u**2), "signed unit equation")
        require(min(b**3 * u**2, d**3 * v**2) == 8, "original start")
    require(Q(1, 3)**2 - Q(1, 2)**3 != Q(1, 72), "wrong orientation accepted")
    print("rejected: unsigned inversion on (8, 9)")

    def square(n):
        return isqrt(n)**2 == n

    tests = [(n, square(n // 8), square(n + 1)) for n in (8, 24, 32)]
    require(tests == [(8, True, True), (24, False, True), (32, True, False)], tests)
    print("rejected: combining endpoint predicates on distinct CRT lifts")

    primes, witness = [5, 7, 11], 35
    require(all(gcd(witness, p) != 1 for p in primes[:2]), "short panel")
    require(prod(primes) > witness and next(p for p in primes if gcd(witness, p) == 1) == 11,
            "witness-product guard")
    p = 11
    residues = {i * i % p for i in range(1, p)}
    require(sum(int(i * i % p in residues) for i in range(p)) == p - 1, "square-degenerate sum")
    print("rejected: undersized prime panel and square-degenerate character bound")


if __name__ == "__main__":
    finite_controls()
    proof_controls()
