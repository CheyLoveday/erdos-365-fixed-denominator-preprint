> Generated reading copy. Edit the Lamport companion and rebuild.

<!-- Source: LAMPORT_COMPANION.md
Source SHA-256: d5992f66c2054cb224c58ab7feeb297368a67a1d10d53bbe95471e157e5f2d72
Generation: python3 -B render.py --out-dir .
-->

# Paper II proof notes

Reconstruct the bound on the original positive starts. In each dyadic box, fix the original interval and curve factor before making any of the local cuts. A discarded subset is assigned a prior estimate, and the remaining subset keeps the same source labels.

## Goal and dependency order

**Goal.** For each $`\varepsilon>0`$ choose a single $`C_\varepsilon>0`$ so that $`S(X)\le C_\varepsilon X^{87/400+\varepsilon}`$ for every real $`X\ge1`$.

1.  Reduce to original source populations in dyadic boxes. Apply the small-product count and build the compact cover.
2.  Use the same cleared evaluation rows in real and modular determinants. Obtain a proper relation or a height bound on the original factor.
3.  Pay the lower shapes and the higher shapes outside the crowded $`(3,2)`$ band. Inside the band, choose the supplier for the actual cusp support.
4.  Count all retained sources with uniform constants, then sum boxes and shells and apply the real cutoff.

[Statement and proof map](PROOF_MAP.md)

## LP1. Original sources and cover

**1.1.** The parity of each prime exponent gives the unique positive square–cube representation, including $`1=1^3 1^2`$. Cross-endpoint coprimality makes $`(b/d,v/u)`$ reduced. Invert both ratios and take the reciprocal polynomial if the box is reversed. The signed gap changes sign and the smaller endpoint remains the start.

**1.2.** Fixed $`bd`$ gives one Pell field, or the factored square case. Fixed $`uv`$ gives a primitive signed level of a separable cubic. Divisor losses are subpower. On the remainder, the two product lower bounds force a compact interval of $`\psi`$ and $`Q=1-3\psi/2`$. The coarse determinant supplies an original grid with at most $`3M+1`$ intervals and boundedly many factors at each seed.

**1.3.** Each discarded singular point or rational intersection of conjugate factors costs a bounded count per interval. The large rectangle tests and the exterior graph tests apply to the same locus and population. At the full-profile $`(5,4)`$ and $`(6,3)`$ rectangles, use the minimum weight of an independent coefficient-row basis. The maximizing weights are $`171m+18`$ and $`159m+15`$. The independent-basis proof sorts rows by weight and keeps each row precisely when it raises the preceding rank. On every order interval the threshold is quadratic in $`\psi`$ and its maximum is an endpoint or stationary value. At equality, use positive slack in the prime scale to dominate the fixed constants.

## LP2. One class, one integer exterior comparison

**2.1.** A nonzero cleared derivative and the denominators make up the integer bad-prime witness for each nonsingular source. Choose a bounded prime list with product larger than the uniform witness bound. For each original source use the first prime avoiding its witness and its actual smooth label.

**2.2.** In one label, derive the formal implicit chart in whichever partial is a unit. Every $`h`$-row integer minor is divisible by $`p^{\binom h2}`$ since its alternating terms need distinct angular powers. A proper rectangle produces a single relation on the entire class once that minor is too small.

**2.3.** In an ambient rectangle remove the shift space of the primitive assigned factor. Its integral shift minors have gcd 1 by injectivity of multiplication after reduction at every prime. The complementary minor vector therefore supplies an integer scalar with the same divisibility. The rescaled shift exterior norm is at least a uniform constant times $`H^\ell`$ in shift dimension $`\ell`$. For a sufficiently crowded occurrence at least one original class has full quotient rank, and the real estimate of LP3 then bounds the same $`H`$.

## LP3. Tilts, the lower shapes and the strip

**3.1.** At seed 1, the jet table is $`\binom jb\binom{2i+3(j-b)}a`$. Rank transports to every positive seed. A coefficient of weighted order at most the tabulated cutoff survives one of the integer tilts $`z=-c_0(w-y)^6`$. The holomorphic monic factor of the fibre roots, including repeated roots, supplies a Taylor chart. Compactness provides uniform radii and bounds. The zero-multiplicity fibre chart contains no assigned source.

**3.2.** Use the mixed-fibre payment on $`1/2-\psi/4-5|\sigma|/4\le\rho`$ before invoking the biquadratic height and support filter. On the strict complement, the lower-shape proof uses regular and small-height graphs, then the at-most-six, seven and eight near-root suppliers. The seven-root step returns to six at the smaller radius unless there are already eight. The node proof uses both branches, an angular determinant and inverse powers. Its final height and resultant alternatives use the same original factor, never an unrelated root catalogue. See the [lower-shape suppliers](SUPPORT.md#lower-shape-suppliers).

**3.3.** The $`(2,3)`$ proper-rectangle transfer gives $`131/676`$. The higher shapes use the 1,845 prior proper profiles and four added closed intervals on $`[49/125,197/500]`$, plus the 83 ambient height profiles. The uncovered $`(3,2)`$ band is $`[627/2000,71/200]`$. At most $`x^{\theta-m}`$ starts per occurrence cost $`x^{\theta+\varepsilon}`$ in all. Above that threshold, retain the actual occupied factor and its local height bound.

## LP4. Arithmetic payments inside the band

**4.1.** For low cusp support, cross-endpoint coprimality gives both denominator restrictions. A fixed denominator pair gives a bounded intersection or a regular special curve. For top degree eight, $`d\mid c_{30}`$. At fixed $`d`$, the integral quadratic in $`t=v/u`$ gives $`u\mid A_d(b)`$ and
```math

B_d(b)^2-4A_d(b)C_d(b)=\bigl(2A_d(b)v/u+B_d(b)\bigr)^2.

```
The right side is an integer square. Geometric integrality over $`\mathbb C`$ makes the left side a nonsquare polynomial up to scalar, of degree at most four. The actual angular window bounds the interval of $`b`$ at that $`d`$. The same factor's height bounds the skew.

**4.2.** Choose a panel of good primes of size comparable to the square root of the interval length, up to the logarithm. Away from zeros, square values give a large quadratic character sum. Square this sum. Diagonals are trivial. Off-diagonals factor by CRT and use the all-frequency bound in E03, including the zero frequency in Fourier completion. This yields the square-root interval estimate and the strict top-eight exponent.

**4.3.** For top degree 9, 10 or 12, keep the heights of all irreducible factors and all root positions tied to the same cusp polynomial. Directly pay short and shared-catalogue windows. Outside them, use the integer discriminant and resultant together with the joint height budget. Rebuild the ordered root compositions and use each rational dual on its bound case. Handle the two pure cubes with their actual missing coefficients and discriminant or square-root separation, as in M1.08.

## LP5. Global transfer

For the mixed-fibre input, reduce the valuation of $`\alpha=1+dv\sqrt{\eta d}`$ modulo cubes, form the binary cubic trace equation on the inverse ideal and use the signed quadratic-field 3-torsion average. Include the split algebra. The resulting skew payment is used in LP3.2.

Every original source uses one of LP1–LP4 or the mixed-fibre estimate. At closed profile boundaries either applicable payment is valid. Choose the fixed rectangle degrees before the shell threshold, and absorb the cover slack and dyadic logarithms within the prescribed loss. Include the finite initial range in the constant. The identity $`S(X)=S(\lfloor X\rfloor)`$ transfers the estimate to the stated domain.

## Reconstruction checks

- Recompute why a repeated Taylor mode has zero determinant and why the row rank, in addition to its weight, matters at the two full-profile extrema.
- Check the actual gap for $`(8,9)`$ in both orientations. Show which cross-endpoint gcd is used when reducing the top-eight equation modulo $`u`$.
- Explain why the diagonal loss and zero-frequency term still permit the square-root interval count.
- If a profile or pure-cube key is removed, identify the exact source class that loses its supplier. The certificate verifier detects the missing key. The ordinary proof gives its meaning.
