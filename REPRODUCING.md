<!-- Package reader generated from REPRODUCING.md
Source SHA-256: c6ef8c91940b0e7a04a2d0f82b3426ef6da90b2a63eeff7d8ee90ec2fe2cb246
Generation: common/stage.py
-->

# Reproduce Paper II

From the unpacked edition, use Python 3.13 for the arithmetic replay, and the documented Pandoc 3.9.0.2, Tectonic 0.16.9 and cached v33 bundle for rendering.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B render.py --out-dir .
~~~

## Ordinary proof certificates

~~~sh
counting=support/counting
m1="$counting/qualification/m1-87-400"
frontier="$counting/archive/erdos-code/var/validation/p0365-subquarter-deep-review-20261125/screened/review"
(
  cd "$m1"
  shasum -a 256 -c REVIEW_INPUTS.sha256
)
python3.13 -B "$m1/verify_profiles.py"
python3.13 -B "$m1/verify_roots.py"
python3.13 -B "$m1/check_controls.py"
python3.13 -B "$frontier/frontier_global_profile.py"
python3.13 -B "$counting/candidate/check_interval_occupancy.py"
python3.13 -B "$counting/candidate/check_multisheet_integration.py"
python3.13 -B "$counting/candidate/check_eight_root_reduction.py"
python3.13 -B "$counting/candidate/check_nodal_intervals.py"
~~~

Expect 1,849 proper and 83 ambient keys, 4,220 compositions, 5,163 exact mass duals at least $4003/160000$ away from unit mass, and two exception labels. The independent frontier calculation has maxima $8576/43065$ and $792193/3973536$. Use the [proof inventory](SUPPORT.md) for the original-source applications and the ordinary pure-cube arguments.

## Lean scope

The staged `lean/` directory has the published toolchain, Lake lock and shared target/proof dependencies with the selected M1 source. With Lean 4.35.0 and the pinned dependencies available, run the named module targets.

~~~sh
cd lean
lake build +E365M1.Aggregation +E365M1.Complements
~~~

For the generated finite proof tables use the selected M1 generator procedures. The Python replay above independently checks the frozen arithmetic inputs. The candidate uses existing focused Lean evidence and has no new Lean replay record. [Formal scope](FORMAL_VERIFICATION.md) · [M1 generator and historical replay instructions](support/counting/qualification/m1-87-400/lean/README.md)
