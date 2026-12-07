"""Rebuild necessary root inequalities and check the archived duals by case ID."""
import csv
import hashlib
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from pathlib import Path

from verify_profiles import CAP, DELTA, HERE, MESH_FLOOR, WINDOW, require

ARCHIVE = HERE.parents[1] / "archive/received/2026-11-26-2175/received"
BINDINGS = HERE / "ROOT_CASES.csv"
SUPPORT = {2 * i + 3 * j for i in range(4) for j in range(3)}


def compositions(total):
    # Lexicographic cut locations give the original order after sorting the parts.
    for parts in sorted(tuple(b - a for a, b in zip((0,) + cuts, cuts + (total,)))
                        for mask in range(1 << (total - 1))
                        for cuts in [tuple(i for i in range(1, total) if mask & (1 << (i - 1)))]):
        yield parts


def pair_cap(size, counts, e, f):
    d, g = counts[e], counts[f]
    if e != f:
        return max(Q(g, e), Q(d, f), Q(d * g, size))
    return max(Q(d - 1, e), Q(comb(d, 2), size), Q((d // 2) * ((d + 1) // 2), size))


def coarse_excludes(top, bottom, parts):
    size = top - 6
    degree = top - bottom
    counts = Counter(parts)
    cap, remaining, cost, prefix = WINDOW, Q(1), Q(0), 0
    for i, e in enumerate(parts):
        d = counts[e]
        catalogue = CAP * max(Q(d + 1, e), Q(comb(d + 1, 2), size))
        if catalogue < MESH_FLOOR - DELTA:
            cap = min(cap, catalogue + DELTA)
        cap = min([cap] + [CAP * pair_cap(size, counts, e, f) for f in set(parts[:i])])
        added = min(remaining, e * cap)
        remaining -= added
        cost += prefix * added
        prefix += e
    budget = CAP * max(degree - min(parts), Q(sum(a * b for a, b in combinations(parts, 2)), size))
    return remaining > 0 or cost > budget


def restricted_growth(parts):
    """Independent partitions via slot labels, constrained by equal multiplicity."""
    def visit(labels, block_types):
        i = len(labels)
        if i == len(parts):
            yield tuple(tuple(j for j, label in enumerate(labels) if label == k)
                        for k in range(len(block_types)))
            return
        for k, e in enumerate(block_types):
            if e == parts[i]:
                yield from visit(labels + (k,), block_types)
        yield from visit(labels + (len(block_types),), block_types + (parts[i],))

    yield from visit((), ())


def archived_partitions(parts):
    """Recover row/column and cursor order from the received right-to-left insertion."""
    groups = [tuple(i for i, e in enumerate(parts) if e == kind) for kind in dict.fromkeys(parts)]
    inventories = []
    for group in groups:
        ordered = [()]
        for i in reversed(group):
            next_order = []
            for blocks in ordered:
                next_order.append(((i,),) + blocks)
                for k, block in enumerate(blocks):
                    next_order.append(blocks[:k] + ((i,) + block,) + blocks[k + 1:])
            ordered = next_order
        inventories.append(ordered)
    for joined in product(*inventories):
        yield sum(joined, ())


def case_id(top, bottom, parts, blocks):
    return f"{top}/{bottom}/" + ".".join(map(str, parts)) + "/" + ";".join(
        ".".join(map(str, block)) for block in sorted(blocks))


def cases():
    counts = Counter()
    for top in (9, 10, 12):
        for bottom in sorted(SUPPORT & set(range(top))):
            for parts in compositions(top - bottom):
                counts["compositions"] += 1
                if coarse_excludes(top, bottom, parts):
                    counts["coarse"] += 1
                    continue
                counts["refined"] += 1
                expected = set(restricted_growth(parts))
                for blocks in archived_partitions(parts):
                    canonical = tuple(sorted(blocks))
                    require(canonical in expected, ("duplicate or unexpected partition", parts, blocks))
                    expected.remove(canonical)
                    counts["partitions"] += 1
                    key = case_id(top, bottom, parts, blocks)
                    if (top, bottom, parts) in ((9, 0, (3,) * 3), (12, 0, (3,) * 4)) and len(blocks) == 1:
                        counts["exceptions"] += 1
                        yield key, None
                    else:
                        yield key, inequalities(top, bottom, parts, blocks)
                require(not expected, ("missing partition", top, bottom, parts))
    require(tuple(counts[k] for k in ("compositions", "coarse", "refined", "partitions", "exceptions"))
            == (4220, 4147, 73, 5165, 2), counts)


def inequalities(top, bottom, parts, blocks):
    # Coordinates z, factor heights nu, then ordered proximity variables t.
    nblock = len(blocks)
    degree = top - bottom
    sizes = [len(bl) for bl in blocks]
    multiplicities = [parts[bl[0]] for bl in blocks]
    owner = {i: g for g, block in enumerate(blocks, 1) for i in block}
    t = [1 + nblock + i for i in range(len(parts))]
    rows = [({0: top - 6, **dict(enumerate(multiplicities, 1))}, CAP)]
    for i, col in enumerate(t):
        rows.append(({col: 1}, WINDOW))
        if i:
            rows.append(({col: 1, t[i - 1]: -1}, 0))
    pair = {0: -sum(a * b for a, b in combinations(parts, 2))}
    pair.update({k: -e * (degree - e) for k, e in enumerate(multiplicities, 1)})
    pair.update({col: e * sum(parts[:i]) for i, (col, e) in enumerate(zip(t, parts))})
    rows.append((pair, 0))
    for i, col in enumerate(t):
        for j in range(i):
            g, h = owner[i], owner[j]
            d, e = sizes[g - 1], sizes[h - 1]
            row = {col: 1, 0: -comb(d, 2), g: -(d - 1)} if g == h else (
                {col: 1, 0: -d * e, g: -e, h: -d})
            rows.append((row, 0))
    for g, block in enumerate(blocks, 1):
        d = len(block)
        for i in block:
            rows.append(({t[i]: 1, 0: -comb(d + 1, 2), g: -(d + 1)},
                         DELTA + max(0, WINDOW - MESH_FLOOR)))
    return rows, [0] * (nblock + 1) + list(parts)


def digest(record):
    data = json.dumps(record, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def check_dual(record, system):
    rows, objective = system
    kind = record["type"]
    require(kind in {"mass", "infeasible"}, ("unknown dual type", kind))
    left = [Q(0)] * len(objective)
    right = Q(0)
    seen = set()
    for i, value in record["y"]:
        require(type(i) is int and 0 <= i < len(rows) and i not in seen, ("bad dual row", i))
        seen.add(i)
        weight = Q(value)
        require(isinstance(value, str) and weight >= 0, ("bad dual weight", i, value))
        row, rhs = rows[i]
        for col, coeff in row.items():
            left[col] += weight * coeff
        right += weight * rhs
    target = objective if kind == "mass" else [0] * len(objective)
    require(all(l >= r for l, r in zip(left, target)), "dual does not dominate objective")
    margin = int(kind == "mass") - right
    require(margin > 0, ("nonpositive dual margin", margin))
    return kind, margin


def read_bindings(path):
    with path.open(newline="") as handle:
        reader = csv.reader(handle)
        require(next(reader) == ["case_id", "position", "dual_sha256"], "root CSV header")
        return list(map(tuple, reader))


def check_roots(archive, bindings):
    keys = {}
    for key, position, sha in bindings:
        require(key not in keys, ("duplicate root case", key))
        keys[key] = position, sha
    cursor = 0
    counts = Counter()
    margins = {}
    for key, system in cases():
        require(key in keys, ("missing root case", key))
        position, sha = keys.pop(key)
        if system is None:
            require((position, sha) == ("exception", ""), ("exception misbound", key))
            counts["exception"] += 1
            continue
        require(cursor < len(archive), ("missing root record", key))
        record = archive[cursor]
        require((position, sha) == (str(cursor), digest(record)), ("misbound root dual", key))
        try:
            kind, margin = check_dual(record, system)
        except ValueError as exc:
            raise ValueError(f"{key}: {exc}") from exc
        counts[kind] += 1
        margins[kind] = min(margins.get(kind, margin), margin)
        cursor += 1
    require(not keys and cursor == len(archive), "surplus root case or dual")
    require(counts == {"mass": 5163, "exception": 2} and margins["mass"] == Q(4003, 160000),
            (counts, margins))
    require(3 * (WINDOW + 2 * CAP / 3) < 1 and 3 * (WINDOW + CAP / 3) < 1,
            "pure cube numeric margins")
    return counts, margins


if __name__ == "__main__":
    data = json.loads((ARCHIVE / "root_duals.json").read_text())
    print("compositions 4220, coarse 4147, refined 73, partitions 5165")
    print(*check_roots(data, read_bindings(BINDINGS)))
