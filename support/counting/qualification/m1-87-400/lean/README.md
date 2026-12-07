# Lean formalization of E365 M1

This development extends the [87/400 ordinary proof](../PROOF.md) and reuses the published Subquarter definitions of `PairSource` and `PairCount`. The real-cutoff target is `E365M1.RealCount`. The current Lean result `E365M1.realCount_of_boxCount` proves that target from the explicit original-source `BoxCount` estimate at the same exponent. The box estimate remains the mathematical goal of the formalization.

| M1 obligation | Lean contribution |
| --- | --- |
| M1.01 | Both signed orientations preserve the original start and cross-endpoint coprimality. The rational and real normalized gap identities hold for the same tuple. The actual oriented dyadic box gives the uniform normal width $64/x$. |
| M1.03 | Polynomial evaluations at nodes divisible by a common nilpotent have determinant zero when the triangular exponent kills that element. An integer minor with this chart and its original row clearing is divisible by the corresponding prime power. |
| M1.04–05 | A generic lower bound for distinct selected weights. Exact validation of all 1,932 profile keys and inequalities, with the real arithmetic for the four added profile intervals. |
| M1.06 | At both orientations the cusp-support guards imply the two required divisibilities, and the discriminant is an integer square. The sieve's finite second-moment step accepts the prime-panel and correlation estimates as explicit hypotheses. |
| M1.07–08 | Linear dual soundness with explicit error, the denominator-cleared dual rule, coarse arithmetic on 4,220 compositions, the supplied 5,163 refined dual inequalities, and the final scalar inequalities for the exceptional cubes. |
| M1.09 | Dyadic box and shell summation, finite initial range and the real cutoff through `Nat.floor` from `BoxCount`. |

The [formalization status](STATUS.md) records the checked box suppliers and the precise residual count. The compact-box reduction, original occurrence cover, arbitrary-prime-power smooth chart, eight exact jet ranks, the coprime-factor linearization, Chebyshev prime panel with exclusions, and scaled factor estimates are available as Lean theorems. The analytic tilted chart, saturated height transfer, lower-shape machinery, mixed fibres, off-diagonal sieve correlation and the full root-case correspondence remain open.

## Reproduce on the pinned source

Use Lean `v4.35.0`, the published Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`, and a clean odProof checkout at `cecb980fe7c3c7573418027e3a7b05002fdda442`. Run from the standalone counting root. Set `odproof_path` to that checkout.

```sh
set -eu
packet=$PWD/qualification/m1-87-400
published=$PWD/published/v1.0.3-preprint/lean
work=$(mktemp -d)
stage=$work/project
mkdir -p "$stage/E365M1"
cp "$published/lean-toolchain" "$published/lakefile.toml" "$published/lake-manifest.json" "$stage/"
cp -R "$published/PaperTargets" "$published/PaperProofs" "$stage/"
cp "$packet"/lean/E365M1/*.lean "$stage/E365M1/"
cp "$packet/lean/audit/ODProofScratch.lean" "$stage/"
printf '\n[[lean_lib]]\nname = "E365M1"\n' >> "$stage/lakefile.toml"
python3.13 -B "$packet/lean/generate_profiles.py" "$packet/PROFILE_RECTANGLES.csv" "$stage/E365M1/ProfileData.lean"
python3.13 -B "$packet/lean/generate_roots.py" "$packet" "$stage/E365M1/RootData.lean"
cd "$stage"
lake exe cache get Mathlib.Data.Nat.Squarefree Mathlib.Analysis.SpecialFunctions.Pow.Real \
  Mathlib.Tactic.Ring Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum \
  Mathlib.Tactic.FieldSimp Mathlib.Algebra.BigOperators.Group.Finset.Basic \
  Mathlib.LinearAlgebra.Vandermonde Mathlib.Algebra.Polynomial.Div Mathlib.Data.ZMod.Basic
python3.13 -B "$packet/lean/audit/replay.py" "$stage" "$odproof_path" "$work/evidence"
```

For the component replay, stage `audit/ODProofScratchComponents.lean` as `ODProofScratch.lean`, omit `generate_roots.py`, and pass `--components-only` to `audit/replay.py`. This selection still checks all profiles, the coarse root inventory and the general dual inequalities. The full selection adds the generated refined root table and its adverse control.

The generators propose finite term data from the frozen CSV and JSON. The Lean checkers recompute the integer arithmetic with ordinary kernel reduction. The root generator also replays the existing Python binding and refined case inventory. The audit module is compiled separately and is outside the selected proof export. Run the byte-manifest checks from [the qualification packet](../CERTIFICATE_REVIEW.md) before staging.

## Replay the normal-width lemma

From the same staged project, run these commands with the pinned toolchain on `PATH`.

```sh
lake build +E365M1.SourceWidth
printf '%s\n' 'import E365M1.SourceWidth' '#print axioms E365M1.source_normal_width' > WidthReadback.lean
lake env lean WidthReadback.lean
lake env leanexport E365M1.SourceWidth -- E365M1.source_normal_width > width.ndjson
lake env leanchecker --from-export width.ndjson
lake env lean4lean --import width.ndjson
```

## Replay the new box suppliers

On the same pinned stage, copy all the tracked `E365M1/*.lean` sources as
above. The supplier selections do not need the generated profile or root
tables. The tracked jet certificate data can be checked byte for byte.

```sh
python3.13 -B "$packet/lean/generate_jets.py" "$work/TiltedJetData.lean"
cmp "$work/TiltedJetData.lean" "$packet/lean/E365M1/TiltedJetData.lean"
lake exe cache get Mathlib.NumberTheory.Chebyshev Mathlib.Analysis.Polynomial.MahlerMeasure \
  Mathlib.Algebra.MvPolynomial.PDeriv Mathlib.Algebra.Polynomial.Taylor
cp "$packet/lean/audit/ODProofScratchBox.lean" "$stage/ODProofScratch.lean"
python3.13 -B "$packet/lean/audit/replay.py" "$stage" "$odproof_path" "$work/box" --box-suppliers
cp "$packet/lean/audit/ODProofScratchBranches.lean" "$stage/ODProofScratch.lean"
python3.13 -B "$packet/lean/audit/replay.py" "$stage" "$odproof_path" "$work/branches" --branch-bridges
```
