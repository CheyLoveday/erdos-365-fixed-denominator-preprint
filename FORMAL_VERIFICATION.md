# Paper II formal verification

The ordinary proof is the repaired M1 argument. The original-method Lean artefact proves the following implications.

~~~lean
E365M1.realCount_of_boxCount :
  E365M1.BoxCount → E365M1.RealCount

E365M1.realCount_of_compactResidual :
  P0365Subquarter.StewartPrimitiveThue →
  E365M1.CompactResidualBoxCount → E365M1.RealCount
~~~

The conclusion expands to the following.

~~~lean
∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ X : ℝ, 1 ≤ X →
    (P0365Subquarter.PairCount (Nat.floor X) : ℝ) ≤ C * X ^ ((87 / 400 : ℝ) + ε)
~~~

`BoxCount` quantifies over every finite population of the original starts in every sufficiently large real box. One threshold and one constant for each positive loss precede the box and population. `CompactResidualBoxCount` adds the two strict product guards and the compact profile guards. The corresponding full definitions are in the selected `Targets.lean` and `Complements.lean`. The definitions reuse the original `PairSource` and `PairCount`. The all-start conclusion includes a pair if only its smaller endpoint is at or below the cutoff.

## Original-method obligations

The compact residual count needs the remaining proper and ambient rectangle counts, the original nodal $(2,2)$ and finite $(2,3)$ selections, the fixed-denominator sieve applied and summed on the source, and the root-height cases on actual factorizations. The signed quadratic-field average and the relevant field discriminant correspondence remain formal inputs. The all-frequency quartic character estimate, together with the named primitive signed-level input required by the selected route, also has its own supplier boundary.

The hosted M1 evidence covers the selected modules at Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Six checkers passed for a first development export of 98 modules. The later components have individual hosted and focused evidence. Whole-theorem protected comparison and six-checker replay of an original-method `RealCount` await the missing suppliers. See the exact [source selection](SUPPORT.md#formal-sources) and [statement map](PROOF_MAP.md).

The M1 arithmetic replay handles 1,932 profile keys, 4,220 ordered compositions and 5,163 exact rational duals. The two pure cubes use the ordinary geometric argument in M1.08. Section 12 of the [Pandoc publication source](MANUSCRIPT.md) explains the reduction.
