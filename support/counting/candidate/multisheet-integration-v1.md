# Counting on finite covers of the normal coordinate

This review integrates the 25 November multisheet supplement with the original integer assignment and the standalone interval arguments. The assembled result counts several additional populations below $1/5$. The unrestricted count remains open. [Supplied proof source](../archive/erdos-code/var/validation/p0365-multisheet-intake-20261125/screened/latest/MULTISHEET_RESULT.md) · [Intake and provenance](../archive/erdos-code/var/validation/p0365-multisheet-intake-20261125/INTAKE.md).

## Results on the original assignment

Use the original shell $x\le n<2x$, $n=b^3u^2$, $n+1=d^3v^2$, with canonical squarefree $b,d$, and the same interval $I$ and factor $F$ for each assigned start. Write $A=B/E=x^\sigma$, $BE=x^\psi$, $Q=1-3\psi/2$ and $m=9\psi Q/8$. Use the weighted primitive coefficient height $H$ and normalized equation $\Phi(S,T)$ from the interval note. The mesh has $O(x^{m+\varepsilon})$ interval–factor occurrences with the prescribed coarse slack. The earlier complements and skew count fix the same residual profile and shape ranges. [Regular-interval proof](regular-intervals-v1.md) · [Interval-occurrence proof](interval-occupancy-v1.md) · [Residual profiles](REPORT.md#8-what-has-actually-been-closed-below-02).

Put $\rho=792193/3973536$ and $\theta=19999/100000$. At a specified exponent $\beta$, a crowded occurrence has more than $x^{\beta-m}$ starts in the population under consideration. A sheet guard means that **one assigned source** has at most the specified number of cusp roots, counted with multiplicity, within $2x^{-\delta}$ of its normalized $w$-coordinate. The radius exponent $\delta$ is part of each guard. The bounds cover all counted starts on the guarded occurrence.

| Population | Reviewed bound |
| --- | --- |
| Exact $(2,2)$, at most five sheets with radius exponent $1/250$ | Every occurrence is below the $\rho$ crowding cutoff. At balance the exponent $1/125$ also works. |
| Exact $(2,2)$, at most six sheets with radius exponent $1/12000$, $0.3998\le\psi\le0.438$ | At most $O_\varepsilon(x^{m-11/200+\varepsilon})$ occurrences crowded at $\rho$. This is $O_\varepsilon(x^{0.125+\varepsilon})$ at balance. |
| The same six-sheet condition, all residual boxes | $O_\varepsilon(X^{\theta+\varepsilon})$ starts in total. This includes the intermediate profiles of the incoming supplement. |
| Exact $(2,2)$, any sheet count with $\psi\le0.28$ or $\psi\ge0.453$ | $O_\varepsilon(X^{\rho+\varepsilon})$ starts using the automatic eight-sheet bound. |
| The seven higher shapes under the indicated norm and sheet guards | $O_\varepsilon(X^{\rho+\varepsilon})$ starts. |

All upper bounds use fixed degrees before $x$ grows. The finite certificate checks the exponent and root inequalities. The analytic and arithmetic steps supplying those inequalities are given below. [Exact checks](check_multisheet_integration.py).

## Uniform normal projection and determinant

At an actual source set $z=1/n$, $w=\sqrt{s/A}$, where $s=b/d$ and $t=v/u$. The unit equation gives $t=A^{3/2}w^3\sqrt{1+z}$. Thus

$$
G(w,z)=\Phi\bigl(w^2,w^3\sqrt{1+z}\bigr)=0,\qquad P(w)=G(w,0).
$$

For exact $(2,2)$ the cusp substitution has nine distinct exponents $0,2,3,4,5,6,7,8,10$, so $P$ has coefficient norm one. For the higher shapes allow $P$ to have norm $\|P\|_\infty\ge x^{-\nu}$, with the norm here taken over coefficients. Let $D$ bound the degree of $P$.

Centre at the source furnishing the guard and put $r_0=x^{-\delta}$. Among radii from $r_0/2$ to $r_0$, choose one $R$ whose distance from every root distance is at least $c_D r_0$. This is possible by deleting at most $D$ short intervals. On the circle, each root factor divided by $\max(1,|\beta_i|)$ is bounded below by $c'_D r_0$, since the centre is in a fixed compact set. The product formula and coefficient–Mahler comparison give $|P|\gg x^{-\nu-D\delta}$. Also $G-P=O(|z|)$ uniformly on the circle. For $\nu+D\delta<\lambda<1$ and $0<\delta<m$, Rouché gives a constant number $j_0\le k$ of roots inside the circle for all $|z|\le x^{-\lambda}$.

The entire assigned angular interval has width $O(x^{-m})=o(R)$, and the actual $z$-values are $O(x^{-1})$. Hence the same circle and disc contain every assigned source. In particular, an occupied fibre has $j_0\ge1$. This argument needs no real partial derivative bound.

Set $U=(w-w_0)/R$ and $\zeta=z x^\lambda$. The monic polynomial of the $j_0$ roots in $U$ has bounded holomorphic coefficients in $\zeta$. For example, sum the powers of the roots by integrating $U^\ell\,\partial_U G/G$ on the enclosing circle and then use Newton identities. This argument includes collisions and does not choose single-valued sheets. All its roots have absolute value at most one.

A normalized monomial section in $s,t$ is a fixed-degree polynomial in $U$ with bounded holomorphic coefficients in $\zeta$. Divide it by the monic fibre polynomial. The remainder has $U$-degree below $j_0$, and monic division gives bounded holomorphic coefficients through finitely many polynomial operations. There is no division by a moving root gap or by $R$. On actual points the remainder represents the original column. Taylor-expand its coefficients on a smaller $\zeta$-disc of fixed radius. In the evaluation determinant, repeated pairs $(U\text{-power},\zeta\text{-power})$ vanish. Since $|U|\le1$ and $|\zeta|\ll x^{-(1-\lambda)}$, the convergent expansion bounds every $h$-row normalized minor by

$$
O_h\bigl(x^{-W_k(h,\lambda)}\bigr),\qquad
W_k(h,\lambda)=(1-\lambda)\sum_{i=0}^{h-1}\lfloor i/k\rfloor .
$$

This bounds actual evaluations of the columns, including repeated normal coordinates. The finite rank comes from the fibre polynomial rather than an assumption of uniformly bounded derivatives of the individual sheets.

## Primitive height and the six-sheet counts

For an exact $(2,2)$ factor use a rectangle of bidegree $(a,c)$ with $a,c\ge2$. The shift lattice of its multiples has dimension $\ell=(a-1)(c-1)$; its complementary rank is $h=2(a+c)$. Multiplication by a primitive nonzero polynomial is injective over each residue field. This makes the maximal shift minors primitive. At full evaluation rank the signed integer evaluation minors are an integer multiple of the complementary shift minors. The bounded source-wise good-prime list and the smooth-class Vandermonde give $p^{\binom h2}$ dividing all the evaluation minors and hence the common multiplier. Under the centred column scaling of determinant one, the shift exterior norm is $\gg H^\ell$ by compactness of normalized coefficients. This is the same integer minor and the same height as in the regular-interval proof. [Primitive-coefficient argument](regular-intervals-v1.md#how-the-primitive-equation-supplies-a-height-saving).

The integer row clearing gives exponent $h(a\psi+cQ)/2$. Choose $p\asymp x^{\beta-m-\gamma}$, $\gamma=10^{-6}$. If an occurrence crowded at $\beta$ had no full-rank class, proper Bézout intersections would give $O(x^{\beta-m-\gamma})+O(1)$ starts. Therefore its original primitive curve has height exponent bounded above, up to $O(1/\log x)$, by

$$
K_k(a,c;\psi,\beta)=
\frac{h(a\psi+cQ)/2-W_k(h,\lambda)-(\beta-m-\gamma)\binom h2}{\ell}.
$$

The fixed compact boxes and polynomial coefficient heights give uniform constants for the finite rectangle choices. Negative bounds contradict $H\ge1$, which follows from the exact bidegree and a nonzero integer coefficient on the appropriate side of the centred weight. The same calculation on a rectangle with one smaller side gives the proper-intersection criterion with no use of height.

### The original $\rho$ budget

For five sheets use $(a,c)=(300,200)$ and the incoming pairs $(\delta,\lambda)=(1/250,1/20)$ uniformly or $(1/125,17/200)$ at balance. The margin is positive even with $H\ge1$, so these occurrences are light.

For six sheets take $(\delta,\lambda)=(1/12000,1/1000)$ and $(a,c)=(10000,10000)$. At balance the height exponent is $0.113296214\ldots$. On $0.3998\le\psi\le0.438$ it is strictly below $0.114$. On $0.438\le\psi\le0.463$ it is negative. The support and root-count argument from the standalone interval note applies with the height exponent $0.114$, per-curve window exponent $939/4000$ and shared-centre saving $11/200$. The conjugate and factor-height caps use the same primitive factors. The checker verifies the same 1,818 cases with minimum excess $149/1000$. The support margin $Q/2>3(0.114)/2$ and inventory inequality $m-11/200\ge0.114$ hold throughout the band.

This gives the announced $x^{m-11/200+\varepsilon}$ count of crowded occurrences, stronger than the bundle's $x^{m-1/20+\varepsilon}$. The per-occurrence bound $x^{333/1400-m+\varepsilon}$ makes the crowded part $O_\varepsilon(x^{32/175+\varepsilon})$. Light occurrences still use the $\rho$ budget. This route uses the standalone root certificate and avoids dependence on the incoming angular-moment case split.

The prior arc handover plugs into the same height-to-centre argument. If a $(2,2)$ occurrence has one normalized partial at least $x^{-1/100}$, the regular-disc estimate and the rectangle $(30000,20000)$ force $H<x^{0.089}$ on its crowded branch. The same root checker then certifies saving $3/50$ across the residual boxes. This establishes the incidence statement by reusing the existing branch lemma. For the higher shapes the standalone height-dependent regularity bound already includes the prior $x^{-4/125}$ derivative guard. [Prior arc source](../archive/erdos-code/var/validation/p0365-multisheet-intake-20261125/screened/prior_handover/readable/odskills_arc/e365_odskills_arc/RESULT.md).

### All six-sheet profiles at $0.19999$

Keep the six-sheet radius and normal loss and use $\beta=\theta$. Vary the fixed rectangle with $\psi$. On each interval of length $1/1000$ choose from $(2500j,10000)$ and their transposes for $1\le j\le32$. The checker compares the quadratic $K_6$ against each required height bound by exact endpoint and stationary-point tests. It proves a strict upper bound

$$
K_6 <
\min\!\left\{\frac{143}{1000},\
m-\frac{19}{500},\
\frac Q2-\frac{1/2-\psi/4-\rho}{5}-\frac1{10000}\right\}
$$

on all residual profiles. The least certified slack exceeds $0.00063$. The last bound gives the support margin after the earlier skew count, since surviving boxes have $|\sigma|<(4/5)(1/2-\psi/4-\rho)$.

Use the root-catalogue proof with height exponent at most $0.143$, short-window exponent $117/500$ and shared-centre saving $19/500$. The only added root split concerns a degree-four factor $g$ appearing squared in support $(0,10)$, with a simple root elsewhere. Use the second closest conjugate's exponent $t$. The individual discriminant budget gives $t\le3\nu_g+3\sigma+o(1)$, where $\nu_g=\log_x(\mathcal M(g(A^{1/2}\cdot))/A^2)$. The height budget gives $2\nu_g+5\sigma/2\le\kappa+o(1)$, hence $t\le3\kappa/2-3\sigma/4+o(1)$. If $t\le1/5$, cap that slot at $1/5$. If $t>1/5$, then

$$
\sigma\le\frac43\left(\frac{3(0.143)}2-\frac15\right)+o(1)=:\sigma_{\max}+o(1),
\qquad
\nu_g\ge\frac1{15}-\sigma_{\max}-o(1).
$$

Before bounding the pair budget by the total height, its factor contribution is $\sum_f e_f(D-e_f)\nu_f$. Write this as

$$
(D-e_*)\sum_f e_f\nu_f-\sum_f e_f(e_f-e_*)\nu_f .
$$

Here $e_*=1$ and the selected quartic has $e_g=2$. Retaining this one negative term reduces the pair budget by $2\nu_g$ in the second branch. Keeping the same Mahler height in the discriminant and aggregate inequalities gives the reduction.

The exact check covers 1,833 cap cases and finds least positive excess $11/1000$. Since all shared catalogue exponents are at most the per-box height cutoff $m-19/500$, the crowded count is $O_\varepsilon(x^{m-19/500+\varepsilon})$. The six-column window bound handles all points outside those centres with slack below $\theta-m$. The total crowded source cost is $O_\varepsilon(x^{333/1400-19/500+\varepsilon})$, with exponent $0.199857142\ldots<\theta$. Light occurrences cost $O_\varepsilon(x^{\theta+\varepsilon})$. This covers the full six-sheet sector on every original residual box, including the band between the two profile payments in the bundle.

## What else transfers

On a proper rectangle $(4096,q-1)$ or $(r-1,4096)$, use the same $W_k$ and count $O(1)$ per smooth class by proper intersection. The profile threshold is $m+\max(0,\min_j c_j)$, where $c_j$ is the difference of the clearing exponent and $W_k$, divided by $\binom h2$ for that rectangle. The maximum with zero accounts for the original interval inventory. The higher-shape guards use $\delta=1/50000$, $\lambda=1/500$ and cusp coefficient norm at least $x^{-1/2000}$. All seven stated guards give thresholds below $\rho$. In particular the safe $(4,2)$ ceiling is $3/16$; the smaller number in the supplement omits that inventory term.

The $(2,3)$ norm guard is automatic because its cusp exponents are distinct. For $(3,2)$ the only collision is the pair of terms in $T^2-S^3$. If the cusp norm is less than $x^{-1/2000}$, all other normalized coefficients are small and $\Phi$ is a scalar times $T^2-S^3$ plus a polynomial of coefficient norm $O(x^{-1/2000})$. The scalar is bounded away from zero because the normalized coefficient norm was one. Its $T$-derivative at the compact positive source is bounded away from zero, so the regular proof covers that occurrence. In larger shapes the multiplier of $T^2-S^3$ is a polynomial and may vanish near the source. The small-cusp-norm branch for those shapes still requires an estimate.

The predecessor's fifth-moment calculation gives a separate guard for $(5,2)$ and $(5,3)$. Put $\mathcal L=2S\partial_S+3T\partial_T$. At sources with $|\mathcal L^5\Phi(S,T)|\ge x^{-1/100}$, the corresponding cusp derivative $(w\partial_w)^5P(w)$ has the same lower bound up to a fixed factor. The transfer error is $O(x^{-1})$ and $P(w)=O(x^{-1})$ on actual sources. In the $\log w$ coordinate, split where the fifth derivative has fixed sign and exceeds the lower bound. Its threshold sets have boundedly many components because it is a fixed-degree polynomial in $w$. The finite-difference inequality on the connected cusp sublevel components gives windows of width $O(x^{-99/500})$. The $(4,3)$ determinant is proper on both shapes. Its 20-column clearing is $30-5\psi$, and the least 20 distinct jet weights at that width sum to $13113/500$. The resulting uniform threshold is $19366687/97470000=0.1986938237\ldots<\rho$. This direction needs neither a sheet bound nor a lower bound on the full cusp coefficient norm. [Earlier fifth-moment calculation](../archive/erdos-code/var/validation/p0365-multisheet-intake-20261125/screened/prior_handover/readable/shared_vector/shape_cert.py).

## Seven and eight nearby roots

For a normalized exact $(2,2)$, nine roots cannot cluster at a positive centre in a shrinking disk. Otherwise coefficient compactness and monic division would give a nonzero limit polynomial with a root of multiplicity at least nine. The jets of orders zero through eight on the nine cusp powers form an invertible matrix at any positive centre. Therefore every occurrence has at most eight local roots for large $x$ at the stated radius. This proves the exterior proper-rectangle payments in the table.

At balance the $7$- and $8$-sheet height exponents for a crowded occurrence at $\rho$ are respectively $0.3036199908\ldots$ and $0.4463628308\ldots$. This lowers the earlier unrestricted-in-derivative height ceiling of $0.73$. Uniformly in the residual boxes at $\theta$, the corresponding ceilings are $0.364$ and $0.52$. The checker uses the same finite rectangle schedule. These are height ceilings for crowded occurrences, not total counting exponents.

Two exact-contact cases can already be removed.

* A local cluster consisting of one genuine septuple root is covered at $\theta$. The root is rational, by degree at most ten. In the oriented box, the upper support endpoint $b_0$ must be 8 or 10, since a degree-seven pure power would have a nonzero coefficient at the missing exponent one. For $b_0=8$ the missing first coefficient forces the cusp polynomial to be a dilation of $(w-1)^7(7w+1)$. Its inverse cusp substitution has normal partial $-90$ at $(1,1)$, so occurrences near the contact fit the regular count. For $b_0=10$, height exponent at most $0.364$ gives a linear-factor catalogue exponent $\Gamma\le2(0.364)/7=0.104$. The other roots carry at most $3\delta+o(1)$ of the value mass under the seven-sheet guard. The normalized proximity exponent of the septuple root is therefore at least $(1-3\delta)/7-o(1)>\Gamma+19/500$. The catalogue count applies on the original interval grid.
* An exact eightfold positive root gives, up to dilation and scalar, $(w-1)^8(w^2+8w+1)$. The jets through order seven have a one-dimensional kernel. Its inverse cusp substitution has both partials zero at the contact, so a geometrically integral exact $(2,2)$ instance has genus zero and is covered by the archived genus-zero theorem. [Genus-zero count](../archive/erdos-code/docs/research/2026-10-19-p0365-latest-intake/source/C.CORE.md#25-genus-zero-union-theorem).

The previous crowded real control has cusp restriction $w^2(w-1)^5[N(w-1)+1]$ before dilation. Its local count is six and its height is $x^{0.642}$. The normal-cover determinant excludes that height in a crowded six-sheet **integer** occurrence. The step enforcing this distinction is primitive integer modular divisibility. [Previous real control](interval-occupancy-v1.md#a-smooth-real-family-in-the-remaining-height-range).

A more precise disk choice can replace the crude $D\delta$ loss. On the circle avoiding all root distances, $|w-\beta_j|\gg\max(R,|w_0-\beta_j|)$. Dividing by the usual root normalization and multiplying gives the required Rouché loss $\nu+\sum_j e_j\min(\delta,t_j)$, with any fixed positive slack, where $t_j$ is the normalized proximity exponent at the seed. This permits a smaller disk to trade the number of enclosed roots against the normal loss. The remaining test is whether that trade and the shared height budgets control the crowded configurations with seven or eight nearby roots. The prior relaxed eight-simple-root control survives the current scalar filters.

The unrestricted estimate still needs the remaining seven- and eight-root $(2,2)$ populations and the higher-shape guard failures. The $0.23425$ historical candidate remains separately attributed. Its stored LP result does not enter the bounds here. [Review and replay status](../archive/erdos-code/var/validation/p0365-multisheet-intake-20261125/INTAKE.md).
