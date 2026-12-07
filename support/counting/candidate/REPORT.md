<!-- Generated GitHub reading copy. Do not edit directly.
Source: archive/erdos-code/var/validation/p0365-subquarter-deep-review-20261125/screened/erdos365_deep_review.md
Source SHA-256: c1a1468c5165b71766133458f238dc873c4534a8f78fdd54d20fe4507eadfba9
Generation command: python3 -I -B scripts/render_candidate.py
-->

# Erdős 365: deep mathematical review and an unconditional improvement candidate

**Review date:** 25 November 2026.  
**Selected exponent:** $`\theta=2349/10000=0.2349`$.  
**Status:** complete research proof candidate, with written arithmetic and analytic reductions, parallel adversarial checks, and exact finite certificates. This is not a Lean proof or an externally refereed theorem. The sub-$`1/5`$ bound for the full counting function is not established.

## 1. Result and scope

Let
```math
S(X)=\#\{1\le n\le X:n,n+1\text{ are powerful}\}.
```
The strongest conservatively rounded argument selected in this review is
```math
\boxed{S(X)\ll_\varepsilon X^{2349/10000+\varepsilon}.}
```
It improves the pinned manuscript's exponent by
```math
\frac{333}{1400}-\frac{2349}{10000}
=\frac{207}{70000}=0.002957142857\ldots.
```
The argument uses no conjectural class-group, elliptic-rank, occupancy, or energy estimate. Its external arithmetic inputs are Stewart's coefficient-uniform bound for separable binary form equations and the Davenport–Heilbronn mean for quadratic class-group 3-torsion. Both were checked against primary sources.

Three developments carry the improvement:

1. A primitive cofactor bound controls the weighted height of an inherited exact $`(2,2)`$ curve. This part of the earlier proposal survives review.
2. Restricting that curve to $`(s,t)=(w^2,w^3)`$, and using discriminants, resultants, and its two missing powers, counts the inherited sources through short intervals. This replaces the much weaker enumeration of every small coefficient vector followed by a general quartic point bound.
3. A fixed mixed-fibre descent gives a separate averaged bound for skew boxes. It permits a larger height cutoff in the critical profile band.

A separate computation closes a source-defined complementary sector with exponent
```math
\rho=\frac{792193}{3973536}=0.199367263817\ldots,
```
but leaves explicitly specified inherited components unpaid. This is a sector bound, not a full-population sub-$`0.2`$ theorem.

## 2. Source and dependency record

The baseline is Chey Loveday, *A Subquarter Exponent for Consecutive Powerful Numbers*, 22 November 2026, at commit

`fb35576cc6748ffb7bc039d257e1ac36296024a4`.

[Pinned manuscript](https://github.com/CheyLoveday/erdos-code/blob/fb35576cc6748ffb7bc039d257e1ac36296024a4/research/papers/p0365-subquarter-v1/manuscript/MANUSCRIPT.md).

The accompanying package includes its fetched text and the separate proof modules. The retained ingredients are the canonical source injection; fixed-product Pell and cubic Thue complements; the internal coarse polynomial with uniform degree and polynomial height; bounded source-wise good-prime selection; smooth-class determinant divisibility; and the graph/ruling count, including all exceptional branches. The review checks the new argument against those interfaces. It does not claim a new formal verification of the entire baseline manuscript.

External sources:

- C. L. Stewart, *On the number of solutions of polynomial congruences and Thue equations*, JAMS 4 (1991), 793–835, especially pp. 795–796. The applicable consequence bounds primitive solutions of a content-one separable degree-$`r`$ binary form at nonzero level $`h`$ by $`2800r^{1+\omega(|h|)}`$, uniformly in its coefficients. [Primary paper](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s0894-0347-1991-1119199-x_0.pdf).
- M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second order terms*, Theorems 2 and 4. The quadratic-field 3-torsion averages are unconditional for both signs of the discriminant. Only their linear upper bounds are needed here. [Primary paper](https://arxiv.org/pdf/1005.0672).

Walsh's uniform projective curve theorem was also verified while auditing the original small-height proposal, but the selected improvement below does not require it. [Walsh, Theorem 1.1](https://arxiv.org/pdf/1308.0574).

## 3. Common notation and the retained counting scheme

Every source has unique positive coordinates
```math
n=b^3u^2,\qquad n+1=d^3v^2,\qquad d^3v^2-b^3u^2=1,
```
where $`b,d`$ are squarefree and $`\gcd(bu,dv)=1`$. In particular $`\gcd(b,d)=\gcd(u,v)=1`$, so $`(s,t)=(b/d,v/u)`$ determines the source. Same-endpoint coprimality is never assumed.

In a shell and kernel box,
```math
x\le n\le2x,\quad b\asymp B,\ d\asymp E,
\quad BE=x^\psi,\quad A=B/E=x^\sigma,
```
write
```math
U=x^{1/2}B^{-3/2},\quad V=x^{1/2}E^{-3/2},\quad
m(\psi)=\frac98\psi\left(1-\frac32\psi\right).
```
The coarse cover has $`O(M)`$ original relative intervals, with
$`M=\lceil x^{(1+\delta)m(\psi)}\rceil`$. Each interval has boundedly many irreducible factors of uniformly bounded degree and polynomial coefficient height. Source-wise good primes have size
```math
p\asymp x^{\theta+\delta}/M.
```
The total new class inventory is $`O(x^{\theta+\delta})`$, before arbitrarily small counting losses. Singular coarse points cost $`O(M)`$.

Small products $`bd\le x^\theta`$ and $`uv\le x^\theta`$ are paid using the baseline Pell and Thue bounds. The residual profile remains in the compact region required by the coarse producer: replacing the old cutoff by the new one does not invalidate that hypothesis.

## 4. Primitive cofactors: the surviving advance from the original proposal

Use the nine integral columns
```math
\bigl(b^i d^{2-i}v^j u^{2-j}\bigr)_{0\le i,j\le2}.
```
On an original interval starting at $`a_I`$, put
```math
s=a_I(1+z)^2,\qquad
t=a_I^{3/2}\bigl((1+z)^3+\beta\bigr),
\quad |z|\ll M^{-1},\quad |\beta|\ll x^{-1}.
```
The normalized columns are finite polynomials
$`(1+z)^{2i}((1+z)^3+\beta)^j`$. For
$`1/6<\mu=\log_x M<1/5`$, the eight smallest distinct monomial weights sum to $`21\mu+1`$, and the nine smallest sum to $`22\mu+2`$. Exact jet minors confirm these orders are present.

The resulting bounds, uniformly in skew, are
```math
|\Delta_9|\ll x^{7-9\psi/2}M^{-22},
```
and, for the eight-row cofactor omitting $`(i,j)`$,
```math
|C_{ij}|\ll x^{7-4\psi}M^{-21}
a_I^{5/2-i-3j/2}.
```
The modular estimates concern these same integer minors:
$`p^{36}\mid\Delta_9`$ and $`p^{28}\mid C_{ij}`$.

Suppose an actual coarse factor
$`F(s,t)=\sum c_{ij}s^it^j`$ is primitive, irreducible, and of exact bidegree $`(2,2)`$, and the class has rank eight. Its signed cofactor vector equals $`\lambda(c_{ij})`$. Primitivity gives $`\lambda\in\mathbb Z`$ and $`p^{28}\mid\lambda`$. Therefore
```math
H_A(F):=\max_{i,j}|c_{ij}|A^{i+3j/2-5/2}
\ll x^{K(\psi)},
\qquad K(\psi)=7-4\psi+7m(\psi)-28\theta
```
at zero slack, with the precise $`\mu,\delta`$ expression recorded in the proof module.

If the rank is at most seven, a second independent $`(2,2)`$ relation gives a proper intersection and boundedly many points. If a coarse factor lies outside that rectangle, the nine-column relation already gives a proper intersection. Factors with one coordinate degree at most one use the baseline graph/ruling treatment. Consequently the only new population requiring a global count is the rank-eight exact $`(2,2)`$ population with this weighted height bound.

The signed leading-vector and tangential classifications developed during the review give independent weaker improvements. They are retained in the package as verified alternatives; the selected $`0.2349`$ argument only uses the unsigned height bound above.

## 5. A mixed-fibre estimate and its valid average

For either orientation write
$`d^3v^2-b^3u^2=\eta`$, $`\eta\in\{1,-1\}`$, and fix $`d,u`$. Work in the maximal order of
$`\mathbb K=\mathbb Q(\sqrt{\eta d})`$, and put
```math
\alpha=1+dv\sqrt{\eta d},\qquad
\operatorname{Tr}\alpha=2,\qquad
N\alpha=-\eta b^3u^2.
```
The case $`(\eta,d)=(1,1)`$ uses the split algebra $`\mathbb Q\times\mathbb Q`$.

The ideals $`(\alpha)`$ and $`(\bar\alpha)`$ have no common prime divisor away from 2. Thus
```math
(\alpha)=\mathfrak A\mathfrak C^3,
```
where the exponents in $`\mathfrak A`$ are 0, 1 or 2 and it is supported over primes dividing $`2u`$. At an odd prime dividing $`u`$, its nonzero exponent modulo three is fixed by $`u`$, with at most two choices of prime above that rational prime. There are at most nine choices at 2. Hence the number of possible $`\mathfrak A`$ is $`O(2^{\omega(u)})`$.

For each $`\mathfrak A`$, the class equation
$`[\mathfrak C]^3=[\mathfrak A]^{-1}`$ has at most
$`h_3(\mathbb K)=|\mathrm{Cl}(\mathbb K)[3]|`$ solutions. Choose an integral representative $`\mathfrak C_0`$ of one such class and a generator $`\xi`$ of $`\mathfrak A\mathfrak C_0^3`$. Then
```math
\alpha=\epsilon\xi\gamma^3,\qquad \gamma\in\mathfrak C_0^{-1},
```
with only boundedly many choices of $`\epsilon`$ modulo unit cubes. On a lattice basis of $`\mathfrak C_0^{-1}`$, the trace is an integral binary cubic: integrality follows from $`\xi\mathfrak C_0^{-3}=\mathfrak A`$. Its discriminant is nonzero, since over the two embeddings it is a sum of two nonzero multiples of cubes of independent linear forms. Every solution of the trace equation at level 2 is primitive. Its content divides 2; a unimodular basis change ensures full affine degree three. Stewart therefore gives an absolute bound per class and residual unit, irrespective of generator or coefficient size.

This proves the standalone fibre bound
```math
\#\{(b,v)>0:d^3v^2-b^3u^2=\eta\}
\ll 2^{\omega(u)}h_3\!\left(\mathbb Q(\sqrt{\eta d})\right).
```
In the split case the same proof is coordinatewise cube extraction from $`v-1`$ and $`v+1`$.

Now discard all auxiliary-curve and residue restrictions and sum over **all** squarefree denominator kernels $`d\le2E`$. Their signed quadratic discriminants are distinct and at most $`8E`$ in absolute value. Davenport–Heilbronn gives $`\sum h_3\ll E`$, while $`\sum_{u\ll U}2^{\omega(u)}\ll U\log(2+U)`$. Reversing orientation gives the second alternative:
```math
\boxed{N_{\rm box}\ll
\min\{EU\log(2+U),\ BV\log(2+V)\}.}
```
In exponent notation this is
```math
N_{\rm box}\ll_\varepsilon
x^{1/2-\psi/4-5|\sigma|/4+\varepsilon}.
```
The average is over a complete range of original quadratic-field labels, with nonnegative terms. It is not an average over an uncounted or selected family of auxiliary cubic fields.

## 6. Root clusters replace the old small-height catalogue

After orientation take $`\sigma\ge0`$. Pay the boxes covered by the preceding fibre estimate. In the remaining boxes the source divisibilities and the actual cofactor height imply that the minimum and maximum degrees of
```math
P(w)=F(w^2,w^3)
```
belong respectively to $`\{0,2\}`$ and $`\{8,10\}`$. Indeed a missing pair of highest coefficients makes $`u\mid c_{02}`$; a missing pair of lowest coefficients makes $`v\mid c_{20}`$. Both are impossible in the remaining box ranges. The final certificate checks the uniform margins.

Write these degrees as $`a,b`$, set $`D=b-a`$, $`c=5-a`$, $`Q=P/w^a`$, and $`R=A^{1/2}`$. The source parameter $`y=\sqrt{s/A}`$ lies in a fixed compact positive interval, and
```math
M(Q(R\cdot))\ll x^\kappa R^c,
\qquad |Q(Ry)|\ll M(Q(R\cdot))x^{-1},
```
where $`M`$ here denotes Mahler measure, not the coarse interval count. Also
$`0\le\sigma\le2\kappa/(b-5)`$.

Let the distinct scaled roots be $`\beta_j`$, with multiplicities $`e_j`$. Put
```math
r_j=\min\{1,|y-\beta_j|/\max(1,|\beta_j|)\},\quad
t_j=-\log_x r_j,
```
in decreasing order of $`t_j`$, and let $`s_j=\sum_{i<j}e_i`$. The value bound gives
$`\sum e_jt_j\ge1-O(1/\log x)`$.

Factor $`Q`$ into primitive irreducible integer polynomials. Nonzero integer discriminants within factors and nonzero integer resultants between factors give a lower bound for the product of normalized distinct-root distances. If $`e_* = \min e_j`$, the resulting upper bound for the ordered pair sum is
```math
\sum e_js_jt_j\le
(D-e_*)\kappa+
\left[(D-e_*)(5-b)+\frac{D^2-\sum e_j^2}{2}\right]\frac\sigma2
 +O(1/\log x).
```
This includes repeated roots. Maximization over the entire allowed skew interval is exact, since the expression is affine in $`\sigma`$.

The second ingredient is an inventory of the possible algebraic root centers. If a primitive degree-$`d`$ factor occurs to multiplicity $`e`$, multiplying its scaled coefficient ranges gives an explicit exponent for the number of such factors. Several exact support properties improve that exponent:

- A lone root of a specified multiplicity is rational.
- The degrees one and nine are absent from $`F(w^2,w^3)`$. For a cubic factor cubed times a linear factor, this forces $`g_0g_3=9g_1g_2`$. The relation also applies to a reducible cubic comprising all three triple roots.
- Quadratic fourth or fifth powers that exhaust the available support have zero middle coefficient.
- Two roots of the same quadratic factor have a discriminant lower bound on their separation; at most one needs the larger center catalogue.
- When a rational double root and a quadratic triple-root factor coexist, their two coefficient-inventory sizes have product at most $`x^\kappa`$. One therefore belongs to a catalogue of size at most $`x^{\kappa/2+\varepsilon}`$.

These give a finite list of justified caps on the $`t_j`$ for a source outside all counted neighborhoods. The supplied standalone Python certificate enumerates all **800 ordered multiplicity compositions** in the four support patterns, and every necessary exceptional-factor assignment. It computes the minimum possible pair sum by filling the allowed prefix masses in increasing cost order. All arithmetic uses exact fractions. At
```math
\kappa=179/1000,\quad \lambda_{\rm low}=19/100,
\quad \eta=3/1000,
```
the least excess over the permitted pair sum is exactly $`3/100`$. The worst multiplicity pattern is $`(2,3,2,3)`$ at support $`(0,10)`$. Thus every source enters a counted neighborhood. The program verifies a finite inequality; the accompanying proofs justify all its caps and its coverage of actual factors.

There are two neighborhood counts:

**Per-curve neighborhoods.** Each known curve contributes only boundedly many windows of relative width $`x^{-0.19}`$. Apply the graph determinant directly on that known curve. No coarse-production condition is needed for this new width. A graph relation has no common component with an irreducible exact $`(2,2)`$ curve. Summing over the $`O(x^{m(\psi)+o(1)})`$ originally emitted curves gives the checked exponent at most $`0.233843950983`$.

**Shared algebraic centers.** A catalogue with exponent $`\Gamma`$ gives windows of relative width $`x^{-\Gamma-\eta}`$, shared by every coarse curve using that factor. Count the centers once per box, cover those windows by the original regular interval grid, and apply the baseline graph count on each occupied original interval. The total exponent is at most
```math
\frac{333}{1400}-\eta=\frac{411}{1750}
=0.234857142857\ldots.
```
Use height cutoff $`0.179`$ to the left of $`\psi=0.388`$, and $`0.15`$ to its right. The actual cofactor height permits both, and $`\Gamma+\eta<m(\psi)`$ in the respective bands. Each shared window therefore meets $`O(1+M x^{-\Gamma-\eta})`$ original intervals. This avoids paying the same root catalogue separately in every interval.

## 7. Global assembly and exact margins

Use the new argument on
```math
L=3821/10000\le\psi\le R=203/500,
```
and the baseline graph determinant outside that band, with the new target prime scale. The exact certificate gives:

| Quantity | Bound or value |
|---|---:|
| Selected exponent | $`0.2349`$ |
| Old envelope at the left boundary | $`0.234893130602679`$ |
| Old envelope at the right boundary | $`0.234504455357143`$ |
| Largest emitted weighted height exponent | $`0.178807656875<0.179`$ |
| Height exponent at the cutoff $`\psi=0.388`$ | $`0.147999<0.15`$ |
| Nine-column threshold on the band | $`<0.218038`$ |
| Per-curve neighborhood charge | $`\le0.233843950983`$ |
| Shared-center neighborhood charge | $`0.234857142857`$ |
| Singular/coarse interval inventory | $`\le3/16+o(1)`$ |
| Minimum finite root-certificate gap | $`3/100`$ |

All five older real-error branches, not only the former maximum, are checked outside the band. The smallest selected global exponent margin is
$`307749/44800000000>0`$ at the left boundary. The source-support margin is greater than $`0.0007023`$. Every perturbation can therefore be made uniformly smaller than the relevant positive margins: fix the coarse slack first, then the divisor and counting losses, then the finite initial cutoff. Dyadic boxes, shells, and all logarithmic factors fit the final $`+\varepsilon`$. The finite head is absorbed in its constant. No sampled optimization is used to claim a uniform profile inequality.

## 8. What has actually been closed below 0.2

Exact jet ranks for larger rectangles give the complementary exponent
$`\rho=792193/3973536`$. The remaining bidegrees are:

| Profile range | Possible unpaid inherited bidegrees |
|---|---|
| $`\psi\le0.255`$ or $`\psi\ge0.463`$ | None |
| $`0.255<\psi<0.394`$ | $`(a,b)`$ with $`2\le a\le5,\ 2\le b\le3`$ |
| $`0.394\le\psi<0.463`$ | $`(2,2),(2,3),(3,2),(3,3)`$ |

These statements concern the source assignment in the specified determinant cover. They do not assert that the unpaid population is empty or already small. The mixed-fibre lemma also pays sufficiently skew boxes independently of their inherited bidegree. At $`\psi=2/5`$, it has exponent $`2/5-5|\sigma|/4`$, reaching $`1/5`$ at $`|\sigma|=4/25`$.

The review also proves a restricted method obstruction. At the balanced profile, an ordinary generic real determinant estimate combined only with $`p^{\binom h2}`$ divisibility cannot reach $`1/5`$ on a fixed space of polynomial sections independent on an inherited $`(2,2)`$ curve. The proof uses its restriction dimension and the filtration by powers of $`t^2-s^3`$. It covers arbitrary fixed rectangle degrees and sparse supports. It does **not** exclude arithmetic coefficient information, adapted curves, finer use of the actual real locus, or other counting methods. It is not a lower bound for $`S(X)`$.

The remaining task toward a full sub-$`0.2`$ bound is therefore substantive: count those surviving balanced inherited families at the required scale. Increasing a free determinant's degree already crosses $`0.2`$; it does not discharge that population.

## 9. Verification and deliverables

The review used three parallel mathematical analyses, followed by cross-review and a separate root-level rational certificate. The checks include signed jet determinants, bidegree and rank exceptions, coefficient primitivity, skew normalization, the integral trace cubic, the applicability of the unweighted quadratic-field average, every root-pattern assignment, the original interval inventory, and the global profile extrema.

Run from the extracted `review` directory:

```bash
python final_certificate.py
python small_height_cluster_refined.py
python frontier_global_profile.py
```

These selected certificates use the Python standard library. The auxiliary symbolic jet scripts use SymPy. The package records which calculations support full counts and which support only complementary sectors or method obstructions. Earlier weaker routes are retained with their own scope; they are not additional hypotheses of the selected bound.

**Established review outcome:** a complete unconditional improvement candidate at $`0.2349`$, a separately useful averaged mixed-fibre lemma, and an explicit description of the unpaid sub-$`0.2`$ sectors. The unrestricted sub-$`0.2`$ bound and Erdős's fixed-power logarithmic conjecture remain unresolved.
