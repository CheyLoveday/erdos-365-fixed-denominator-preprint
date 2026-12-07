"""Bind each immutable M1 mass dual to its exact root partition in Lean."""
import argparse
import json
import sys
from fractions import Fraction
from math import lcm
from pathlib import Path

CHUNK_SIZE = 48


def root_terms(packet):
    sys.path.insert(0, str(packet.resolve()))
    import verify_roots as m

    # Replay the archived stable binding and full Python inventory before
    # emitting any terms. Lean reconstructs the linear rows independently.
    archive = json.loads((m.ARCHIVE / "root_duals.json").read_text())
    bindings = m.read_bindings(m.BINDINGS)
    m.check_roots(archive, bindings)
    by_case = {key: (pos, digest) for key, pos, digest in bindings}
    for top in (9, 10, 12):
        for bottom in sorted(m.SUPPORT & set(range(top))):
            for parts in m.compositions(top - bottom):
                if m.coarse_excludes(top, bottom, parts):
                    continue
                for blocks in m.archived_partitions(parts):
                    case = m.case_id(top, bottom, parts, blocks)
                    pos, sha = by_case.pop(case)
                    if pos == "exception":
                        continue
                    dual = archive[int(pos)]
                    if dual["type"] != "mass" or m.digest(dual) != sha:
                        raise ValueError(f"unexpected dual at {case}")
                    weights = [(i, Fraction(y)) for i, y in dual["y"]]
                    den = lcm(*(y.denominator for _, y in weights))
                    nums = [(i, int(y * den)) for i, y in weights]
                    if not all(y >= 0 for _, y in nums):
                        raise ValueError(f"negative dual at {case}")
                    yield (
                        f"⟨{top}, {bottom}, {list(parts)}, {[list(b) for b in blocks]}, "
                        f"{den}, {nums}⟩"
                    )
    if by_case:
        raise ValueError("unbound root cases")


def write_modules(rows, output):
    header = "/- Generated from the pinned root duals and stable binding. -/"
    names = []
    chunks = []
    for index in range(0, len(rows), CHUNK_SIZE):
        size = min(CHUNK_SIZE, len(rows) - index)
        name = f"rootChunk{index // CHUNK_SIZE}"
        names.append(name)
        chunks.append([
            f"def {name} : List RootCase := [",
            ",\n".join(f"  {row}" for row in rows[index:index + size]),
            "]",
            f"theorem {name}_valid : {name}.all rootDualCheck = true := by decide",
            f"theorem {name}_length : {name}.length = {size} := by decide",
        ])
    imports = []
    for index in range(0, len(chunks), 8):
        name = f"RootChunks{index // 8}"
        imports.append(f"import E365M1.{name}")
        source = [header, "import E365M1.RootCheck", "namespace E365M1",
                  "set_option maxHeartbeats 0", "set_option maxRecDepth 18000"]
        for chunk in chunks[index:index + 8]:
            source.extend(chunk)
        source.append("end E365M1")
        output.with_name(f"{name}.lean").write_text("\n".join(source) + "\n")
    source = [header, *imports, "namespace E365M1",
              "def checkedRootCases : List RootCase :=\n  " + " ++\n  ".join(names)]
    source.append("theorem checkedRootCases_valid : checkedRootCases.all rootDualCheck = true := by")
    rules = ["checkedRootCases", "List.all_append", *(f"{name}_valid" for name in names)]
    source.append("  simp only [" + ",\n    ".join(rules) + ", Bool.and_true]")
    source.append("theorem checkedRootCases_count : checkedRootCases.length = 5163 := by")
    rules = ["checkedRootCases", "List.length_append", *(f"{name}_length" for name in names)]
    source.append("  simp only [" + ",\n    ".join(rules) + "]")
    source.extend(["  all_goals rfl", "end E365M1"])
    output.write_text("\n".join(source) + "\n")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    write_modules(list(root_terms(args.packet)), args.output)


if __name__ == "__main__":
    main()
