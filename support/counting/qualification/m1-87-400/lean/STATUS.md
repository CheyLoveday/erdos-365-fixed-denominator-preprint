# E365 M1 Lean status

**Partial formalization.** The M1 ordinary proof remains qualified for downstream review. The new Lean project proves the original-start aggregation implication `E365M1.BoxCount → E365M1.RealCount` at exactly $87/400$. The M1 small-product split now reduces that input to `E365M1.CompactResidualBoxCount` under the same precisely stated Stewart premise as the published proof. The estimate on the compact residual remains open in Lean.

## Checked components

- [Targets and aggregation](E365M1/Targets.lean) retain the published `PairSource` and `PairCount`, including the smaller endpoint and real floor. [Aggregation proof](E365M1/Aggregation.lean)
- The [orientation](E365M1/Source.lean), [normal scaling](E365M1/Scaling.lean), [actual-box normal width](E365M1/SourceWidth.lean) and [fixed-coordinate arithmetic](E365M1/Boundary.lean) work on the original signed tuple. These lemmas supply the integral divisibilities and square discriminant used by the top-8 branch.
- The [modular determinant](E365M1/Modular.lean) works for any positive number of polynomial columns and gives the integer minor's exact exponent $\binom n2$. Its polynomial-chart premise is explicit.
- The [profile verifier](E365M1/ProfileCheck.lean) checks the complete 1,932-cell key list, including the four supplementary intervals. The [weight inequality](E365M1/WeightLower.lean) and [supplementary strip estimate](E365M1/Strip.lean) are independent real and integer lemmas.
- The [square-sieve second moment](E365M1/SquareSieve.lean) proves the counting bound from a positive-size panel, its lower bound on square values, and diagonal and off-diagonal correlation estimates.
- The [root proofs](E365M1/RootBounds.lean) give real dual soundness, its exact integer-scaled version with a perturbation, and the two pure-cube scalar mass budgets. The [coarse checker](E365M1/RootCoarse.lean) recomputes 4,147 coarse exclusions over 4,220 compositions. The [refined checker](E365M1/RootCheck.lean) rebuilds rows and checks the 5,163 supplied mass duals at margin at least $4003/160000$. The binding and refined partition inventory use the frozen M1 Python verifier before Lean term generation.

## Checked box suppliers

| M1 step | New Lean result |
| --- | --- |
| 02, original cover | The [small-product cutoff](E365M1/Complements.lean) reduces the counting obligation to the actual compact residual box, with the original starts and the larger multiplier and kernel products. The [cover and baseline](E365M1/CompactCover.lean) give one original grid of at most $3M+1$ intervals, uniformly bounded primitive rationally irreducible factor lists, and the baseline count in each original interval under the published Stewart premise. |
| 03, modular comparison | The [smooth chart](E365M1/SmoothChart.lean) is derived at arbitrary positive precision from an actual rational curve value and either nonzero partial at the common residue. Its application uses exactly the original cleared integer rows for any selected rectangle columns. The [strict-bound lemma](E365M1/BranchGeometry.lean) turns a strict real upper bound on that same integer minor into vanishing. |
| 04, tilted jets | [Eight exact left inverses](E365M1/TiltedJetData.lean) prove the seed-one row cutoffs in characteristic zero, including all seven M1.04 shapes and the $(2,2)$ control. The bounded family of integer tilts [detects a nonzero coefficient polynomial](E365M1/BranchGeometry.lean). The [factor multiplication derivative](E365M1/FactorLinearization.lean) has a unique inverse with the required degree bounds at a coprime factorization, including the cluster factor $\xi^m$. |
| 06, square sieve | The [arithmetic suppliers](E365M1/BranchGeometry.lean) prove the length bound at fixed denominator and the nonsquare discriminant over a field when the quadratic there is irreducible. The [prime and character suppliers](E365M1/SievePrimes.lean) and [panel consumer](E365M1/SievePanel.lean) derive a positive-size panel at $R=\sqrt L$ and the square-value lower bound after deleting divisors of a polynomially bounded bad-prime product. Chebyshev's inequalities on $(R,16R]$ suffice. The count still takes the actual off-diagonal interval estimate and the bad-reduction product as inputs. |
| 07, root normalization | The [Mahler and root lemmas](E365M1/RootGeometry.lean) prove the lower bound on logarithmic mass for the canonical complex root multiset, the lower bound on scaled integer factor height and the coefficient envelope at every original coefficient index. |

## Hosted development

The [hosted verification index](audit/hosted-2026-12-02.json) binds the 48 checked modules to their source digests, dependency tables and per-stage receipts.

The current implementation adds the following checked suppliers on Lean
4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All checks
in this tranche ran through the hosted odProof CLI.

| M1 step | Proved Lean components |
| --- | --- |
| 02, 03 and 07 | The [original indexed factor cover](E365M1/OriginalGrid.lean) retains the same starts and shows each source lies on a listed bounded-height factor. The [angular window estimate](E365M1/AngularWindows.lean) bounds the number of original grid intervals by $128M(hi-lo)+5$ in both orientations. The [prime assignment](E365M1/PrimeScale.lean) works at the improved ambient scale. |
| 03 | The [shift-minor theorem](E365M1/ShiftMinors.lean) produces a surviving translated-column minor modulo each prime for a primitive bivariate curve. The [Bézout argument](E365M1/PrimitiveMinors.lean) makes the proportionality scalar integral and transfers common divisibility. |
| 04 | [Bounded tilt selection](E365M1/TiltedSeed.lean) bounds seed multiplicity. [Analytic factorization](E365M1/MonicFactorChart.lean) and the [parametric root chart](E365M1/FamilyRootChart.lean) handle repeated roots. [Section reduction](E365M1/MonicRemainders.lean) preserves evaluation at the monic roots. [Cauchy's estimate](E365M1/TaylorTail.lean) supplies a uniform Taylor bound on a common disc over any compact parameter set. |
| 06 | The original fixed-denominator [discriminant polynomial](E365M1/TopEightPolynomial.lean) has degree at most four and takes square values at the assigned starts. [Fourier completion](E365M1/IntervalFourier.lean) and [CRT frequency factorization](E365M1/CRTFourier.lean) include the zero frequency and repeated residues. |
| 07 | [Joint root heights](E365M1/JointRootHeights.lean) give the scaled Mahler measure identity for a supplied integral factorization and the normalized pair-distance inequality. [Root partitions](E365M1/RootPartitions.lean) checks the independent finite inventory of 5,165 keys and proves completeness of the positive-composition generator. |

[Root coverage](E365M1/RootCoverage.lean) proves every independently enumerated
refined key reaches a checked archived dual or one of the two pure-cube
keys. It rejects a same-length table with one missing key replaced by a
duplicate. The theorem consumes the generated `E365M1.RootData` module.

[The reduced Taylor chart](E365M1/UniformReducedChart.lean) joins the local
monic factorization, analytic reduction and a uniform Taylor tail on a
closed parameter ball. Its separate nonroot chart gives the empty case.

The normalized coefficients of each actual nonzero integral factor and its seed belong to a fixed compact set. Positive local radii give a finite cover with uniform bounds. [Lean source](E365M1/CompactTiltParameters.lean)

The integral jet matrices at seed one apply to the actual translated cusp polynomial at every nonzero seed. On all eight shapes an integer tilt gives the certified bound on seed multiplicity, including at the normalized original factor. [Lean source](E365M1/CuspJetTransport.lean)

The tilted curve and every monomial section have analytic normal-coordinate coefficients. Every nonzero limiting coefficient vector at a nonzero seed admits an empty neighborhood or a positive-multiplicity chart with reduced Taylor bounds at its nearby roots. [Lean source](E365M1/TiltPolynomialChart.lean)

A repeated Taylor mode contributes zero to the determinant. The finite expansion and a separate remainder mode for each column give the full weight saving for injective selections. [Lean source](E365M1/WeightedAlternant.lean)

For the indicated chart coefficients, widths and weight cutoff, the explicit weighted bound holds on the scaled matrix of the specified source numerators, denominators and columns. [Lean source](E365M1/TaylorEvaluation.lean)

The scaled matrix is related by exact row and column factors to the integral rectangle used on the same smooth residue class. A strict bound and modular divisibility force the integer minor to vanish. [Lean source](E365M1/ClearedRectangle.lean)

For any fixed ordered set of shifts the translated-column maximal minors have sup norm at least a positive constant times the coefficient sup norm raised to the number of shifts. [Lean source](E365M1/ShiftExterior.lean)

Gauss’s lemma and the denominator rescaling give a nonsquare discriminant over the complex rational function field and exclude scalar multiples of polynomial squares at every nonzero denominator. [Lean source](E365M1/QuadraticSection.lean)

For an actual geometrically irreducible integral factor in the degree-eight branch, the one polynomial at its original denominator has degree at most four, is nonsquare up to complex scalar, and takes a square at every assigned source numerator. [Lean source](E365M1/PlaneSieveFactor.lean)

The 5,165 independent keys and the archived dual keys together with two pure cubes are permutations of each other. Both lists are duplicate-free. [Lean source](E365M1/RootKeyBijection.lean)

Every original rational zero lies on the chosen tilted curve. Its polynomial sections evaluate to the actual scaled matrix entries, and its normal width is bounded by the signed gap plus the sixth power of the tangential width. [Lean source](E365M1/TiltSourceRows.lean)

A single tilt and compact neighborhood work for all columns of a fixed rectangle and all nearby roots. The chart radius and coefficient bound are uniform over the normalized source factors and seeds. [Lean source](E365M1/CommonSourceCharts.lean)

The original scaled matrix satisfies the weighted determinant estimate with one constant chosen before the box, its factor, its seed and its rows. The remaining hypotheses are numerical inequalities on the source coordinates and Taylor weights. [Lean source](E365M1/SourceClassMinor.lean)

On the closed supplementary (4,2) strip, the nine Taylor weights save at least 22μ + 2. Under the original row widths and strict comparison with p^36, all nine-point minors vanish and one bounded nonzero integer (2,2) relation holds across the whole residue class. [Lean source](E365M1/FirstProfileMinor.lean)

For any two curves with a rationally irreducible first curve of positive outer degree that does not divide the second, eliminating one ratio bounds the number of original starts by (m+n)Dm. Here m and n are the outer degrees and D bounds the inner degrees. Full vertical fibers and repeated ratio labels are accounted for. [Lean source](E365M1/ProperIntersection.lean)

On the original grid, a single large-shell threshold gives both tilted widths, uniformly for either signed orientation and for every one of the three candidate tilts on the supplementary strip. [Lean source](E365M1/OriginalStripWidths.lean)

For the supplementary nine columns the true row and column clearing factor is at most 8⁹ X^(9(1−ψ/2)). The strict p^36 comparison follows from the dyadic box at the chosen prime scale over the whole closed strip. [Lean source](E365M1/StripClearing.lean)

For an original rationally irreducible (4,2) factor with a nonzero term of first degree four, a common nonzero (2,2) relation bounds the smooth-class population by 48 original starts. [Lean source](E365M1/RelationPopulation.lean)

For sufficiently large boxes throughout the supplementary (4,2) strip, every original smooth residue class contains at most 48 starts at the stated prime scale. [Lean source](E365M1/StripPopulation.lean)

On the closed interval 49/125 ≤ ψ ≤ 197/500 the original coarse producer covers every start. The starts assigned to factors of first degree four and second degree at most two satisfy the 87/400 bound, with one constant before the box. The proof accounts for singular sources, every smooth class, all prime labels and the rounded interval count. [Lean source](E365M1/StripTotals.lean)

The full Fourier weight on a translated integer interval of length L is at most L + 2N(1 + log N), even for L > N. Under E03 this gives the completed two-prime correlation for squarefree quartics, including frequency zero. [Lean source](E365M1/IntervalCorrelation.lean)

At a good reduction of the actual integer polynomial the discarded square factor contributes at most four exceptional roots per prime to any complete Fourier coefficient. Under E03 the interval correlation bound now holds for the original Legendre symbols at both good primes. [Lean source](E365M1/SieveReduction.lean)

Every integral polynomial of degree at most four that is nonsquare up to complex scalar has an integer factorization P = Q²J. The nonzero product of 2, the two leading coefficients and Res(J,J′) excludes every prime where this factorization fails to give a good reduction. [Lean source](E365M1/GoodReductionProduct.lean)

For coefficients bounded by H, the same excluded primes divide a positive integer of size at most 2(80H)²·5040(320H+1)⁷. The bound follows from the Mahler measure of the integral factors and the degree-seven Sylvester determinant. [Lean source](E365M1/QuarticProductHeight.lean)

Assuming E03, a translated integer interval of length L with polynomially bounded coordinates, quartic coefficients and length contains at most C X^ε(1+√L) square values of the original nonsquare-up-to-scalar polynomial. Integral zeros and short intervals are included. [Lean source](E365M1/QuarticIntervalSieve.lean)

For the original degree-eight factor the rational zero gives its cleared integer equation. The first-degree-three boundary coefficient is nonzero, every allowed denominator divides it, and the fixed-denominator discriminant has coefficient bound 400H⁸. [Lean source](E365M1/TopEightSourceData.lean)

The three named input statements are [Stewart through degree 17](E365M1/StewartInput.lean),
[the signed quadratic class-group average](E365M1/QuadraticTorsionInput.lean)
and [the all-frequency quartic character sum](E365M1/QuarticCharacterInput.lean).
The Stewart adapter supplies the published degree-11 interface. The
quadratic module proves fundamentalness and injectivity of its arithmetic
discriminant labels. Field discriminant correspondence and the three
literature proofs remain open.

## Remaining implication

The precise open counting input is [`E365M1.CompactResidualBoxCount`](E365M1/Complements.lean). It requires one constant for every finite population of original starts in all the admitted compact dyadic boxes, at exponent $87/400+\varepsilon$ for each $\varepsilon>0$. The open formal suppliers are:

1. The proper (4,2) supplementary strip is paid on the original cover. Extend the counting proof to the remaining shapes and parameter intervals. For the ambient rectangles, prove centered diagonal rescaling and complementary-minor proportionality. Apply the published singular-source bound, handle geometrically reducible occurrences and transfer the inherited independent-jet exclusions.
2. Count the original nodal $(2,2)$ populations in the six-, seven- and eight-root regimes. Prove the signed mixed-fibre ideal descent, split case, exact source recovery and field discriminant correspondence. Supply one finite rectangle choice for the $(2,3)$ count.
3. Use the original equation and fixed-denominator coefficient bound in the conditional quartic sieve; count multiplicities, sum over divisors of the boundary coefficient, then sum the original grid intervals.
4. Derive the joint discriminant, resultant and height rows, the shared-root window inventory and the two pure-cube geometric bounds for the actual factorizations. Bind the realized partitions to the duplicate-free checked inventory. Sum the remaining source populations with one uniform constant as required by `CompactResidualBoxCount`.

Proving the remaining count and the applicable literature inputs is required for a complete kernel proof of `RealCount`. The original target and source definitions are unchanged.

## Scope of assurance

All six odProof checkers passed on the hosted first development export of
98 modules. The strict axiom audit also passed. Subsequent development
components have focused build and axiom readbacks. The six-checker replay
and independent statement comparison for `E365M1.RealCount` remain pending.

The new selections passed Lean's native checker and the independent Lean4Lean kernel on two sealed exports. The 21-declaration box selection covers the compact source cover, smooth minors, prime supply and root normalization. The 16-declaration branch selection covers the jet ranks, polynomial factor linearization, interval bridge and sieve panel. Both runs checked the selected statements and transitive axioms through odProof's focused reader. [Box supplier receipt](BOX_SUPPLIERS.json)

The component selection passed 34 declarations through Lean and Lean4Lean against the same export. See the [component receipt](COMPONENTS.json) for the exact export SHA-256, method, declaration names, protected comparisons and transitive axioms.

The replay targets the named component declarations. The expanded selection passed 36 declarations through Lean and Lean4Lean on one shared export. It includes the 5,163 refined root certificates and the negative control for a corrupted dual. The two generated term tables reproduced byte for byte. The scope and export identity are in the [refined receipt](REFINED.json).

The normal-width lemma passed both kernels on a separate shared export. [Width receipt](SOURCE_WIDTH.json)

The separately compiled audit carries protected `PairSource`, `PairCount`, exponent and real-target body comparisons. It tests both signs on the genuine pair $8,9$, the overlapping $288,289$ tuple, the (0,1) cutoffs, an omitted profile row, and a destroyed dual. The checker rejects a deliberately different protected theorem type. The local workflow uses the pinned odProof focused reader and checker arguments with the installed macOS Lean binaries. The full Linux role-runner and a whole-theorem comparison are separate.
