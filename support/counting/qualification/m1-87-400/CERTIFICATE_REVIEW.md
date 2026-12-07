# Finite certificate review

The frozen inputs are the [received archive and original receipts](../../archive/received/2026-11-26-2175/INTAKE.md). Their results are replayed separately from the supplementary work. Fresh archival stdout matched `profile.out`, `root.out` and `root_replay.out` byte for byte with Python 3.13 and NumPy 2.4.5 for rectangle selection. The supplied LP replay requires only the standard library.

| Population | Validated inventory |
| --- | --- |
| Proper profile cells from archive | 1,845 |
| Supplementary proper intervals | 4 |
| Ambient height cells in the $(3,2)$ band | 83 |
| Ordered root compositions | 4,220 |
| Coarse rule exclusions | 4,147 |
| Compositions refined | 73 |
| Refined partitions | 5,165 |
| Terminal objective duals | 5,163, minimum gap $4003/160000$ |
| Terminal infeasibility duals | 0 |
| Pure-cube exceptions | 2, separate written proof |

[PROFILE_RECTANGLES.csv](PROFILE_RECTANGLES.csv) retains the original menu selections and the four supplementary rectangles. [verify_profiles.py](verify_profiles.py) derives the exact key set from the cover, recomputes endpoint and stationary mesh extrema and checks the same rational weighted sums independently of NumPy. The finite jet ranks are recomputed by rational row elimination.

[ROOT_CASES.csv](ROOT_CASES.csv) binds each stable case ID to a zero-based position and the digest of its canonical JSON dual, or to a designated pure-cube exception. A case ID is the top degree, bottom degree, ordered multiplicity composition and canonical partition of its zero-based slots, separated by slashes. The original dual JSON remains unchanged. [verify_roots.py](verify_roots.py) enumerates compositions by cut masks and canonical equal-multiplicity partitions by restricted-growth labels, cross-checks the received partition order, and reconstructs every rational inequality. Its nonnegative dual checks $y^TA\ge c^T$, $y^Tb<1$ for objective records and $y^TA\ge0$, $y^Tb<0$ for infeasibility records, with nonnegative primal variables. Duplicate row indices, unexpected tags and omitted or extra cases fail. The least mass margin is a numerical certificate for the limiting exponent system whose necessity is established in M1.07.

[check_controls.py](check_controls.py) exercises rejected omissions, wrong case binding, a corrupted dual even with recomputed record digest, misuse of an ordinary dual on a pure cube, both source signs, a false CRT witness join, an inadequate prime list, and a square-degenerate character sum. The controls address the proof boundaries represented by the examples.

## Reproduce

From the counting root, using Python 3.13 for the packet:

```sh
cd qualification/m1-87-400
shasum -a 256 -c REVIEW_INPUTS.sha256
python3.13 -B verify_profiles.py
python3.13 -B verify_roots.py
python3.13 -B check_controls.py
```

For the archival stdout replay, from the counting root:

```sh
src=archive/received/2026-11-26-2175/received
scratch=$(mktemp -d)
uv run --no-project --python 3.13 --with numpy==2.4.5 python -B "$src/check_profiles.py" > "$scratch/profile.log"
python3.13 -B "$src/check_roots.py" > "$scratch/root.log"
cmp "$src/profile.out" "$scratch/profile.log"
cmp "$src/root.out" "$scratch/root.log"
cmp "$src/root_replay.out" "$scratch/root.log"
```

The archived stdout comparison and exact replays check finite evidence. The analytic source correspondence comes from [PROOF.md](PROOF.md) and the two scoped reviews.

[Fresh replay output and versions](M1_REPLAY.txt)
