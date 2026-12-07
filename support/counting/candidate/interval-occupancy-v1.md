# Crowded intervals for consecutive powerful numbers

Research note v1. The bounds proved here apply to specified parts of the original interval assignment. The unrestricted sub-$1/5$ estimate remains open.

## Result and scope

Keep the sources $x\le n<2x$, $n=b^3u^2$, $n+1=d^3v^2$, with positive integer coordinates and squarefree $b,d$. Fix a dyadic box with $b\asymp B$, $d\asymp E$. Set $A=B/E=x^\sigma$, $BE=x^\psi$, $Q=1-3\psi/2$ and $m=9\psi Q/8$. The original mesh has $M=\lceil x^{(1+\delta)m}\rceil$ and each interval has boundedly many assigned factors. Write $S=(b/d)/A$, $T=(v/u)/A^{3/2}$. For a primitive factor $F$ of exact bidegree $(r,q)$ let

$$
H=\max_{i,j}|c_{ij}|A^{i+3j/2-(r+3q/2)/2},\qquad
\Phi(S,T)=\frac{F(AS,A^{3/2}T)}{H A^{(r+3q/2)/2}} .
$$

Let $\rho=792193/3973536$. Call an interval–factor occurrence crowded if it has more than $x^{\rho-m}$ assigned starts. The results also hold when crowding is measured after dropping a subset of starts. The archived complementary count leaves $51/200<\psi<463/1000$, with $2\le r\le5$, $2\le q\le3$, and $r\le3$ for $\psi\ge197/500$. The mixed-fibre estimate counts the whole box whenever $1/2-\psi/4-5|\sigma|/4\le\rho$. Geometrically reducible rational factors contribute boundedly many rational points by conjugate Bézout. Exact singular points also have a bounded count per occurrence. [Original residual](REPORT.md#8-what-has-actually-been-closed-below-02) · [Regular-interval proof and notation](regular-intervals-v1.md).

| Population | Bound |
| --- | --- |
| Crowded $(2,2)$ occurrences with $H\le x^{0.14}$ at exact balance $\psi=2/5,\ \sigma=0$ | $O_\varepsilon(x^{0.14+\varepsilon})$ |
| Crowded $(2,2)$ occurrences with $H\le x^{\kappa_0}$ in the other residual boxes | $O_\varepsilon(x^{m-1/25+\varepsilon})$ |
| All occurrences with $H\ge x$ in the eight residual bidegrees | Each occurrence has fewer than $x^{\rho-m}$ starts for large $x$ |
| $(2,2)$ at balance with $H\ge x^{0.73}$ | Each occurrence has fewer than $x^{\rho-m}$ starts for large $x$ |
| Occurrences with a sufficiently large normalized derivative relative to $H$, and $(2,2)$ starts with $|\Phi_T|\le x^{-0.41}$ | Counted at a strict margin below $\rho$ |

Use the exponent

$$
\kappa_0=\min\left\{7/50,\ m-1/25,\ Q/2-|\sigma|/4-1/10000\right\}.
$$

It equals $7/50$ at balance. It exceeds $23/200$ in the boxes left by the mixed-fibre bound. This follows by concavity for $m$, linearity for the bound on $Q/2-|\sigma|/4$, and the two endpoint checks.

## A uniform count in a short window

On a known geometrically integral factor with both bidegrees at least two, a relative $s$-window of width $O(x^{-\lambda})$ admits the two six-column graph tests of bidegree $(2,1)$ and $(1,2)$. In the smooth residue class the modulus is $p^{15}$. The clearing exponents are $3+3\psi/2$ and $6-6\psi$, respectively. The two-block real Vandermonde bound saves the minimum of

$$
j+\lambda\left(\binom{6-j}{2}+\binom j2\right),\qquad 0\le j\le3.
$$

With $\lambda=939/4000$ this minimum is $1+10\lambda$. A vanished minor gives a graph relation having proper intersection with $F$. The source-wise good prime argument gives $O_\varepsilon(x^{p_2(\psi)+\varepsilon})$ assigned starts per window, where

$$
p_2(\psi)=\max\left\{0,\frac{\min(3+3\psi/2,\,6-6\psi)-1-10\lambda}{15}\right\}.
$$

The maximum of $m+p_2(\psi)$ is $5377/27000<\rho$. On the first clearing branch the possible interior maximizer is $49/135$. The second clearing branch decreases past $2/5$. The zero branch is at most $3/16$. Any bounded number of these windows per occurrence therefore puts strictly fewer than $x^{\rho-m}$ starts in each occurrence for large $x$. [Known-curve graph determinant](../archive/erdos-code/var/validation/p0365-subquarter-deep-review-20261125/screened/review/SMALL_HEIGHT_REVIEW.md#3-graph-determinant-on-a-known-curve).

## Small-height biquadratics

Assume $H\le x^\kappa$ with $\kappa\le\kappa_0$. Orient the box so $\sigma\ge0$ by inverting both ratios if needed. Inversion preserves the original counted starts, the height and relative widths. It changes the sign of the unit equation for the reversed tuple. The size of its normalized error remains $O(x^{-1})$.

At a source the coefficient of $t^2$ in $d^2F(b/d,t)$ is divisible by $u$, and the constant term is divisible by $v$. The cleared equation is a binary quadratic in $(v,u)$ with $\gcd(v,u)=1$. If $c_{22}=c_{12}=0$, then $c_{02}\ne0$ by exact degree and $u\mid c_{02}$ since $\gcd(d,u)=1$. But $u\asymp x^{Q/2-3\sigma/4}$ and $|c_{02}|\le x^{\kappa-\sigma/2}$, which contradicts the support margin. If $c_{00}=c_{10}=0$, irreducibility forces $c_{20}\ne0$. The same reduction gives $v\mid c_{20}$, incompatible with $v\asymp x^{Q/2+3\sigma/4}$ and $|c_{20}|\le x^{\kappa+\sigma/2}$.

For the rest of this section $a,b_0$ denote the first and last exponents in $P(w)=F(w^2,w^3)$. The preceding divisibilities imply $a\in\{0,2\}$, $b_0\in\{8,10\}$ and $0\le\sigma\le2\kappa/(b_0-5)$. Put $R=A^{1/2}$, $D=b_0-a$, $c=5-a$ and $P_0(w)=w^{-a}P(w)$. For the actual angular value $y=\sqrt{(b/d)/A}$ one has

$$
\mathcal M(P_0(Rz))\ll x^\kappa R^c,\qquad
|P_0(Ry)|\ll x^{-1}\mathcal M(P_0(Rz)).
$$

Here $\mathcal M$ is Mahler measure in $z$. The second bound follows from the cusp identity and $F=0$ at the same source. The normalization and bounded degree give coefficient–Mahler comparisons uniformly. [Support and root bounds](../archive/erdos-code/var/validation/p0365-subquarter-deep-review-20261125/screened/review/SMALL_HEIGHT_REVIEW.md#81-support-and-normalisation).

Let $\beta_j$ be the distinct roots of $P_0(Rz)$ with multiplicities $e_j$. Order them by decreasing

$$
t_j=-\log_x\min\!\left(1,\frac{|y-\beta_j|}{\max(1,|\beta_j|)}\right),
\qquad s_j=\sum_{i<j}e_i .
$$

The value bound gives $\sum_j e_jt_j\ge1-O(1/\log x)$. Triangle inequalities for normalized root distances and nonzero integer discriminants and resultants give

$$
\sum_j e_js_jt_j
\le (D-e_*)\kappa+
\left[(D-e_*)(5-b_0)+\frac{D^2-\sum_j e_j^2}{2}\right]\frac{\sigma}{2}
+O(1/\log x),\qquad e_*=\min_j e_j .
$$

To see the height dependence, factor $P_0$ into primitive integral $g$ of degree $d_g$ and multiplicity $e_g$. The normalized pair product is bounded below by

$$
R^{(D^2-\sum_j e_j^2)/2}
\prod_g\mathcal M(g(Rz))^{-e_g(D-e_g)} .
$$

The discriminant of a factor supplies its internal pairs. The resultant of distinct factors supplies the cross pairs. Extract $\mathcal M(P_0(Rz))^{-(D-e_*)}$ using $\mathcal M(g(Rz))\ge R^{d_g}$ in the other powers. The triangle bound gives $O(x^{-\sum e_js_jt_j})$ for the same product. [Weighted discriminant argument](REPORT.md#6-root-clusters-replace-the-old-small-height-catalogue).

### Centers shared between different curves

A factor in a catalogue of size $O_\varepsilon(x^{\Gamma+\varepsilon})$ supplies boundedly many real centers. Use a window of radius $O(x^{-\Gamma-1/25})$ at each. The union meets

$$
O_\varepsilon\left(x^{\Gamma+\varepsilon}(1+Mx^{-\Gamma-1/25})\right)
$$

original intervals, at most $O_\varepsilon(x^{m-1/25+\varepsilon})$ when $\Gamma\le m-1/25$. A root entering the window test has bounded modulus since $y$ is in a fixed positive compact interval. The center is $\Re(\beta_j)$, and the window converts back to the original $s$-coordinate, including after inversion. Outside the shared windows and the short per-curve windows, $t_j$ is capped by $\Gamma+1/25$ for usable catalogue roots and by $\lambda$ for every root.

Put $N_g=\mathcal M(g(Rz))/R^{d_g}$. The height product is $\prod_g N_g^{e_g}\ll x^\kappa R^{5-b_0}$. For $N_g\le U$ each integer coefficient $g_i$ is $O(UR^{d_g-i})$, giving $O(U^{d_g+1}R^{d_g(d_g+1)/2})$ factors. A bound on $N_g^{d_g+1}R^{d_g(d_g+1)/2}$ thus bounds the size of the corresponding box-wide catalogue.

The catalogue multipliers below are in units of $\kappa$.

| Multiplicity | Catalogue multiplier |
| --- | --- |
| $2$ | $1$ for a rational root |
| $3$ | $2/3$ for a rational root or three triple roots, $1$ for a quadratic with exactly two triple roots |
| $4$ | $1/2$ for a rational root, $3/4$ for a quadratic |
| $5$ | $2/5$ |
| $6,7,8$ | $1/3$ for $b_0=8$. For $b_0=10$ the multipliers are $1/3,2/7,1/4$ |
| $9,10$ | $2/9,1/5$ |

The linear and generic quadratic bounds follow from the coefficient product and the skew endpoints. With three triple roots, $P_0=g^3L$ in support $(0,10)$, with $g$ a primitive cubic and $L$ linear. The missing first and ninth coefficients give $g_0g_3=9g_1g_2$. Also $|g_0g_3|\ll x^{2\kappa/3}$ by the endpoint coefficients. Divisor bounds count these cubics at that rate with an epsilon loss. A quadratic fifth power exhausts degree ten and its quadratic is even by the missing first coefficient. The endpoint product gives $2\kappa/5$. A quadratic fourth power in degree eight also exhausts the support and is even, since one first or last off-end coefficient is absent. The endpoint product gives $2\kappa/3$, within $3\kappa/4$. [Missing-power catalogues](../archive/erdos-code/var/validation/p0365-subquarter-deep-review-20261125/screened/review/SMALL_HEIGHT_REVIEW.md#9-two-missing-powers-improve-the-catalogues-at-e3-and-4).

### Caps from conjugate separation and shared height

Within a single irreducible factor $g$ of degree $d_g$, all but its nearest conjugate satisfy

$$
t_j\le(d_g-1)\left(\kappa/e_g+
\max\left\{0,\frac{d_g}{2(b_0-5)}-\frac1{e_g}\right\}\kappa\right)
+O(1/\log x).
$$

The normalized pair product within $g$ is at least $R^{d_g(d_g-1)/2}\mathcal M(g(Rz))^{-(d_g-1)}$. Every other pair factor is at most two. Apply the coefficient bound for $g$, maximize the skew term and compare the nearest conjugate to each farther one by the triangle inequality. The checker uses this cap on double-root groups and allows every partition of the double-root slots into irreducible factors.

At most one exceptional triple or quadruple quadratic can occur. If its nearer triple conjugate needs the larger catalogue, its mate is capped at $\kappa/3+O(1/\log x)$. For a quadruple quadratic with $b_0=10$ the cap is $\kappa/4+O(1/\log x)$. For $b_0=8$ the quadratic is even. If one root is close to a positive $y$ the other is bounded away from it. If neither conjugate exceeds the smaller catalogue threshold, both already obey that cap for the contradiction. The checker allows both cases and adds $1/10000$ to the separation estimates.

* If there are two quadratic double factors, $N_f^2N_g^2\ll x^\kappa R^{-5}$. The product of the catalogue parameters $N_f^3R^3,\ N_g^3R^3$ is $\ll x^{3\kappa/2}R^{-3/2}$. One factor has catalogue exponent at most $3\kappa/4$.
* If a quadratic triple factor $g$ needs the larger catalogue and there is a double factor $f$, use $N_f^2N_g^3\ll x^\kappa R^{5-b_0}$. For linear $f$ the catalogue parameters multiply to $O(x^\kappa R^{9-b_0})$. One has exponent at most $\kappa/2$ for $b_0=10$ or $2\kappa/3$ for $b_0=8$. If $f$ is quadratic then $D=b_0=10$. The product of parameters is $O(x^{3\kappa/2}R^{-3/2})$, so one exponent is at most $3\kappa/4$.

Every catalogue exponent used above is at most $\kappa$ and describes a separate box-wide catalogue by the coefficient ranges.

### Finite check and counting consequence

For every ordered composition of $D$, intersect the caps with their prefix minima. Fill the capped masses in increasing order of $s_j$ to minimize $\sum e_js_jt_j$ under the relaxed constraint $\sum e_jt_j\ge1$. The checker tests all four supports at $\kappa=7/50$, which dominates smaller $\kappa$ in both the caps and the budget. It maximizes the budget over the skew endpoints. Among 800 ordered compositions and 1,818 cap cases, 238 have capacity less than one. The other cases have minimum cost exceeding the budget by at least $1/250$. The strict gaps absorb the logarithmic errors for sufficiently large $x$. Exact roots are already in the per-curve windows. [Exact checker](check_interval_occupancy.py).

Every source therefore uses a short per-curve window or a shared center. The per-curve windows alone give fewer than $x^{\rho-m}$ starts in the occurrence. Every crowded low-height occurrence must meet a shared center's window. These meet $O_\varepsilon(x^{m-1/25+\varepsilon})$ original intervals, and each interval contains boundedly many factors. The published per-occurrence cap $O_\varepsilon(x^{333/1400-m+\varepsilon})$ makes the contribution of these crowded occurrences $O_\varepsilon(x^{277/1400+\varepsilon})$. All other low-height occurrences together cost $O_\varepsilon(x^{\rho+\varepsilon})$. [Published per-interval cap](../published/v1.0.3-preprint/source/MANUSCRIPT.md#11-conservative-interval-and-box-inventory).

## Large heights without a real gradient hypothesis

Use the primitive-coefficient minor argument on a rectangle $(a,c)$ with $a\ge r$, $c\ge q$. Write $\ell=(a-r+1)(c-q+1)$, $h=(a+1)(c+1)-\ell$ and $N=\binom h2$. If $h$ independent integer evaluation rows lie in one smooth residue class, the centered exterior product has norm $\gg p^NH^\ell$. Use the ordinary two-variable real expansion of the same product. If $W_h(m)$ is the sum of the least $h$ weights $im+j$ of distinct pairs of nonnegative integers $(i,j)$, the real bound is $O(x^{h(a\psi+cQ)/2-W_h(m)})$. Each monomial determinant with repeated exponent pairs vanishes, which justifies using the least distinct-pair weights. With $H\ge x^\kappa$, rank drops and Bézout applies for any fixed global exponent greater than

$$
m+\frac{h(a\psi+cQ)/2-W_h(m)-\ell\kappa}{N}
$$

and greater than $m$. The good prime argument uses exact nonsingularity at the assigned source and polynomial coefficient height. [Primitive-coefficient minor bound](regular-intervals-v1.md#how-the-primitive-equation-supplies-a-height-saving).

At balance the following rectangles give thresholds below $\rho$.

| Shape | Rectangle | Height cutoff exponent $\kappa$ | Threshold |
| --- | --- | --- | --- |
| $(2,2)$ | $(5,5)$ | $0.73$ | $1893/9500$ |
| $(2,3)$ or $(3,2)$ | $(4,4)$ | $0.76$ | $851/4275$ |
| $(3,3)$ | $(4,4)$ | $0.68$ | $299/1500$ |

The checker covers every residual $\psi$ using intervals of length $1/1000$ and rectangles with sides at most eight. It bounds each closed interval from its midpoint and a derivative bound. The $j$th least weight is at most $(j-1)m$ by the pure angular weights. The sum of angular indices in an active weight set is therefore at most $N$. Thus $m-W_h(m)/N$ is 1-Lipschitz as a function of $m$. Add the absolute slope of the linear clearing term to bound the entire interval. For $\kappa=1$ the worst certified exponent is $382238669/1920000000<\rho$. The uniform strict margins yield a per-occurrence cap below $x^{\rho-m}$ for large $x$.

## Derivatives through the height range

Write $L=2r+3q$ and $\kappa=\log_x H$. The remaining range satisfies $0\le\kappa<1$. If some assigned source has $\max(|\Phi_S|,|\Phi_T|)\ge x^{-\tau}$ with

$$
\tau=\frac{199}{1000}-\frac{2}{L}+\frac{12\kappa}{L^2},
$$

then the branch argument counts the whole occurrence at a strict margin below the crowding cutoff. Use the rectangle $(3k,2k)$ from the regular-interval proof. The threshold as $k$ grows tends to $2/L+\tau-12\kappa/L^2=199/1000$. One fixed sufficiently large $k$ gives a strict margin uniformly over $0\le\kappa\le1$ and the finite shapes. Apply the test where $\tau>0$. Its maximum is less than $m$ throughout the residual profiles, so the holomorphic neighbourhood still contains all assigned sources.

For biquadratics the starts with $|\Phi_T(S,T)|\le x^{-41/100}$ also fit within the short-window count. Put $P_1(y)=\Phi(y^2,y^3)$ and $J(y)=\Phi_T(y^2,y^3)$. The exact cusp identity and Taylor's formula give $|P_1(y)|\ll x^{-1-41/100}$ and $|J(y)|\ll x^{-41/100}$ at such a source. The jets $P_1^{(i)}$ for $0\le i\le6$ and $J^{(i)}$ for $0\le i\le1$ form an invertible map of the nine coefficients. The determinant at $y=1$ has absolute value 81,000 with factorial-normalized jets. At positive $y$ it differs by a power of $y$. Bounded coefficients and compactness give a uniform positive lower bound for one derivative on each of boundedly many real subintervals. On each connected sublevel component, the finite-difference inequality bounds the length by $O(x^{-(1+41/100)/6})$ in the first case or $O(x^{-41/100})$ in the second. Order-zero lower bounds leave the corresponding sublevel empty. Bounded degree bounds the number of components. Both widths are smaller than $x^{-\lambda}$. This counts the individual sources passing the test.

## A smooth real family in the remaining height range

This family keeps the polynomial height, tiny derivatives and a distinct integer start label for each point. The powerful representations in the construction use positive real factors.

Let

$$
C=s+15s^2-6t-20st-6s^2t+15t^2+st^2,\qquad
G=s^2t-5t^2+10st-10s^2+5t-s.
$$

On the cusp $C(w^2,w^3)=w^2(w-1)^6$ and $G(w^2,w^3)=w^2(w-1)^5$. Also $C_t(w^2,w^3)=36(w-1)+O((w-1)^2)$. Set $F_N=NC+G$ with $x^{21/100}\le N\le2x^{21/100}$. For each integer $n$ in the shell, set $s=w^2$, $t=w^3\sqrt{1+1/n}$. At $w=1-k n^{-1/5}$ for $k=1,2$, the expression $F_N/N$ equals

$$
n^{-6/5}(k^6-18k)+o(x^{-6/5})
$$

uniformly in $n,N$. The signs at the endpoints are opposite, so an intervening $w$ lies on $F_N$. Both normalized derivatives have order $x^{-1/5}$ there. The vertical derivative has leading term $36(w-1)$ after division by $N$. The horizontal derivative follows by differentiating the cusp substitution and using the higher vanishing order of $C(w^2,w^3)$.

Choose coprime $p,q$ with $Y\le q<2Y$, $Y=x^{9/125}$, $1<p/q<11/10$ and $7\nmid q$. Möbius inversion over common divisors coprime to seven gives a positive constant times $Y^2$ with error $O(Y\log Y)$, by counting lattice points in the rescaled trapezoids. Choose $N$ in its stated range with $N\equiv0\pmod{\operatorname{lcm}(p,7)}$ and $N\equiv1\pmod q$. The Chinese remainder modulus is $O(x^{18/125})$. For the dilation $F_N((p/q)^2s,(p/q)^3t)$, the integral coefficients at the cusp exponents $2\le e\le8$ are $c_e(N)p^{e-2}q^{8-e}$. The endpoint coefficients before dilation are $N-1$ and $N$. The congruences ensure the dilated coefficients have content one. The height has order $x^{321/500}$, between the balanced cutoffs. The dilation preserves $t^2/s^3=1+1/n$ and changes the normalized derivatives by factors bounded above and below.

Since $N\equiv0\pmod7$, the undilated vertical discriminant reduces to that of $G$, namely $s^4+20s^3-90s^2+80s+25$, squarefree modulo 7. This gives a smooth geometrically integral biquadratic. The cubic of the Jacobian's two-division points reduces to $X^3+2X+6$ modulo 7 and has no root. The dilations preserve these properties. [Quartic covariant](../archive/erdos-code/docs/research/2026-10-19-p0365-latest-intake/source/C.CORE.md#31-an-explicit-polynomial-height-map).

The arcs are within $O(x^{-1/5})$ of their centers $(p/q)^{-2}$ in the $s$-coordinate. Distinct centers are separated by $\gg x^{-18/125}$. Their arcs meet disjoint sets of original intervals for sufficiently small fixed cover slack. Give each center disjoint integer labels in the shell, with a fixed large multiple of $x^{\rho-9/50}$ labels per center. This uses $o(x)$ labels. Each arc meets boundedly many original intervals, so one interval per center contains more than $x^{\rho-9/50}$ labels. Choosing positive real $d\asymp x^{1/5}$ and then $b=sd$, $u=\sqrt{n/b^3}$, $v=tu$ recovers the exact unit equation and the balanced sizes. The resulting $\gg x^{0.144}$ crowded occurrences exceed $x^{0.14+\varepsilon}$ for $\varepsilon<0.004$ in this relaxation. The integer-source bound requires simultaneous integral canonical factors.

## Remaining estimate

At balance the new $(2,2)$ residual has $x^{0.14}<H<x^{0.73}$. Every assigned source in a surviving occurrence has $g=\max(|\Phi_S|,|\Phi_T|)<x^{1/1000}H^{-3/25}$. The individually surviving sources also have $|\Phi_T|>x^{-0.41}$. The remaining bidegrees have their respective high-height cutoffs and relative derivative tests. The count of crowded occurrences on these remaining curves is open.

For balance and shape $(2,2)$, there is a height-dependent alternative to a uniform bound on the number of crowded occurrences. On a stratum with $H\ge x^\kappa$, the $(5,5)$ rectangle and the baseline bound give a per-occurrence exponent at most

$$
\min\left\{\frac{333}{1400}-\frac9{50},\
\max\left(0,\frac{40-1233/50-16\kappa}{190}\right)\right\},
$$

with arbitrary positive exponent slack. The aggregate can use that smaller contribution on the higher strata. A full count still requires an arithmetic bound for integral tuples on the surviving occurrences. This is a self-audited ordinary argument with an exact finite certificate. Independent review and Lean verification are outstanding.

Run the finite checks from the standalone repository.

    python3 -B candidate/check_interval_occupancy.py
