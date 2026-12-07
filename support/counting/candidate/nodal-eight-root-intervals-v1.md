# Crowded eight-root intervals on a biquadratic

26 November 2026. This ordinary proof candidate uses the original integer-source assignment for consecutive powerful numbers. Put $\rho=792193/3973536$ and $\theta=19999/100000$.

| Original population | New bound |
| --- | --- |
| Eight-root $(2,2)$ occurrences crowded at $\rho$, in each residual box | $O_\varepsilon(x^{m-1/25+\varepsilon})$ occurrences. At balance this is $O_\varepsilon(x^{7/50+\varepsilon})$. There is no extra-prime-overlap hypothesis. |
| All assigned $(2,2)$ starts, combining the eight-root result with the previous at-most-seven result | $O_\varepsilon(X^{\theta+\varepsilon})$ across the residual boxes. |
| All assigned $(2,3)$ starts across the residual boxes | $O_\varepsilon(X^{131/676+\varepsilon})$. At exact balance the same projection gives $O_\varepsilon(x^{113/600+\varepsilon})$ for $(3,2)$. |
| Higher bidegrees on occurrences with a uniformly nondegenerate Hessian at an assigned seed, in the coordinates specified below | $O_{\varepsilon,c}(X^{179/912+\varepsilon})$, where $c>0$ is the fixed lower bound for the absolute Hessian determinant. |

The integral-source inputs are the primitive minor inequality, its source-wise smooth-prime cover, proper intersection and the published graph bound per original interval. The new real estimate uses both branches approaching a node. Its transfer to an occurrence count also uses the integer coefficients of the same cusp polynomial. The unrestricted sub-$1/5$ estimate remains open. [Prior assignment and primitive minors](regular-intervals-v1.md) · [Short-window and per-interval bounds](interval-occupancy-v1.md) · [Previous seven-root theorem](eight-root-reduction-v1.md) · [Exact replay](check_nodal_intervals.py).

## Sources and the local node

Fix a shell $x\le n<2x$, $n=b^3u^2$, $n+1=d^3v^2$ in positive canonical integer coordinates. Put $A=B/E$, $BE=x^\psi$, $Q=1-3\psi/2$ and $m=9\psi Q/8$. The source belongs to its original angular interval and assigned primitive geometrically integral factor of bidegree $(r,q)$. There are $O_\varepsilon(x^{m+\varepsilon})$ occurrences per box, with boundedly many factors per interval. The reduced pair $(s,t)=(b/d,v/u)$ determines $n$. In normalized coordinates $S=s/A,\ T=t/A^{3/2}$ put

$$
w=\sqrt S,\qquad z=T-w^3,\qquad
\Xi(w,z)=\Phi(w^2,w^3+z),\qquad P(w)=\Xi(w,0).
$$

On the original positive shell, $|z|\asymp x^{-1}$ since $T=w^3\sqrt{1+1/n}$ and $w$ lies in a fixed positive compact set. All sources of one occurrence have $w$-diameter $O(x^{-m})$. Write $H$ for the centered primitive height and $\kappa=\log_x H$. We use the existing high-height payment to take $\kappa\le1$ when needed.

An eight-root occurrence here has an assigned seed with eight cusp roots, with multiplicity, at distance at most $2x^{-1/12000}$. The complement lies under the previous at-most-seven guard. For $(2,2)$ the nine coefficients of $P$ have maximum absolute value one. Along any convergent sequence of such occurrences the eight vanishing jets at the limiting seed $y$ give a nonzero multiple of

$$
P_{*,y}(w)=(w-y)^8(w^2+8yw+y^2).
$$

The other two roots are simple and stay away from the positive cluster. The Vandermonde matrix on the cusp powers $0,2,3,4,5,6,7,8,10$ gives the one-dimensional kernel. Each power comes from a unique monomial in $\Phi$. At $y=1$ and with leading coefficient one, the lifted $\Xi_*$ has $\Xi_w=\Xi_z=\Xi_{ww}=0$, $\Xi_{wz}=-900$ and $\Xi_{zz}=-768$. Its Hessian determinant is $-810000$. Dilation and scalar multiplication give the same nondegeneracy at every limiting seed. This forces a node on the *limit* and gives a uniform analytic chart for the nearby curves, including smooth ones.

## A determinant that uses both sides of the node

Consider any such convergent sequence, or a sequence of higher bidegree with a fixed positive Hessian-determinant bound at a seed. A limiting nonzero gradient gives the previous ordinary graph estimate with a disk of fixed radius. At a limiting critical point with invertible Hessian there are uniformly bounded local holomorphic coordinates $(U,V)$, with bounded inverse and derivatives on smaller fixed neighborhoods, in which the nearby equation is $UV=\tau$. Here $\tau$ depends only on the occurrence and chart.

For an explicit construction choose a fixed linear coordinate $q_0$ with nonzero second derivative in that direction, and another coordinate $p_0$. Solve $\Xi_{q_0}=0$ for $q_0=q_*(p_0)$ and expand $\Xi=h(p_0)+(q_0-q_*)^2G$ with $G$ a unit. The nonzero Hessian determinant gives a nearby simple critical point $p_*$ of $h$ and $h(p_0)-h(p_*)=(p_0-p_*)^2J$ with $J$ a unit. Local square roots factor the two squares into $UV$ with independent linear parts. This gives $\Xi=UV-\tau$ and the asserted uniformity after shrinking the disks. Interchange $U,V$ if necessary so that $U_0(w)=U(w,0)$ has nonzero derivative at the limit. In these coordinates the cusp $z=0$ is $V=B_0(U)$ and $|z|\asymp|V-B_0(U)|$. All assigned sources eventually lie in a smaller chart. For background on holomorphic parametrization by annuli see [Binyamini and Novikov, *Complex cellular structures*](https://annals.math.princeton.edu/wp-content/uploads/annals-v190-n1-p03-s.pdf).

If $\tau=0$, the sources lie on two analytic disks; on each, the parameter has diameter $O(x^{-m})$. Taylor alternation therefore saves $m\binom h2$ in the exponent of an $h$-row minor. Suppose henceforth $\tau\ne0$. At a source define $w^\circ=U_0^{-1}(U)$, and put $w_*=U_0^{-1}(0)$. The chart gives $|w-w^\circ|\ll x^{-1}$, $|w^\circ-w_*|\asymp|U|$ and the two evaluations

$$
|P(w^\circ)|=|U B_0(U)-\tau|\asymp |U|x^{-1},
\qquad P(w_*)=-\tau.
$$

These evaluations of the same cusp polynomial control the length of the annulus. Set $a=-\log_x|U|$, $D_\tau=-\log_x|\tau|$, and $\nu=-\log_x\mathcal M(P)$, where $\mathcal M$ is Mahler measure. Its bounded coefficient norm gives $\nu\ge-o(1)$, and for the eight-root biquadratics $\nu=o(1)$. For every distinct root $\beta_i$ of $P$ with multiplicity $e_i$ put

$$
t_i=-\log_x\min\{1,|w^\circ-\beta_i|/\max(1,|\beta_i|)\}.
$$

An identically zero cusp restriction forces the irreducible curve to be the cusp, which contains no assigned source. The product formula for $P$ and the triangle inequality from $w^\circ$ to $w_*$ give

$$
1+a=\nu+\sum_i e_i t_i+o(1),\qquad
D_\tau\ge\nu+\sum_i e_i\min(a,t_i)-o(1).
\tag{1}
$$

The truncation at one changes the product by at most a bounded factor on the compact chart. If $a\ge1/4$ or $t_i\ge1/4$, all such sources lie in a bounded number of per-curve angular windows of width $O(x^{-1/4})$, about $w_*$ or the real parts of the relevant roots. The proper six-column test gives aggregate exponent at most $2041/10800$ for these windows across the original cover. Indeed its nonzero branch decreases by $(2/3)(1/4-939/4000)$ from the earlier bound $5377/27000$, and its zero branch is at most $3/16$. [Short-window proof](interval-occupancy-v1.md#a-uniform-count-in-a-short-window).

For the other sources split by the nearest root and by dyadic distances for $|U|$ and each root. There are $O((1+\log x)^{D+1})$ groups per occurrence for fixed degree bound $D$. Within one group exponent errors are $O(1/\log x)$. Put

$$
r_0=\max(m,a,\max_i t_i).
$$

The $U$-diameter of the group is $O(x^{-r_0})$. The three bounds follow respectively from the original interval and $z$ range, the size of $U$ itself, and proximity to the same root in the coordinate $w^\circ$. As $r_0\ge a,t_i$, (1) implies

$$
D_\tau\ \ge\ \frac{a(1+a)}{r_0}-o(1).
\tag{2}
$$

In fact $\min(a,t_i)\ge at_i/r_0$, and the term $(1-a/r_0)\nu$ can be retained. This also handles small cusp coefficient norm on the higher shapes.

Let $N=\binom h2$. Each normalized section is bounded and holomorphic for $|\tau|/c_0<|U|<c_0$ with $V=\tau/U$ and a fixed small $c_0>0$. On a group with $|U|\asymp d=x^{-a}$ expand it in Laurent powers of $Z=U/d$. Cauchy's formula gives coefficient bounds $(C d)^j$ for positive modes $j$ and $(C|\tau|/d)^j$ for modes $-j$, up to a fixed section constant. Distinct modes are required in each nonzero determinant term. For positive limiting $a$ and $b_0=D_\tau-a$ the $k$th smallest cost, starting at $k=0$, among $0,aj,b_0j$ for $j\ge1$ is at least $k a b_0/(a+b_0)$. There are at most $1+t/a+t/b_0$ modes with cost at most $t$.

The alternant of any $h$ distinct Laurent powers on the $Z$-nodes also contains their Vandermonde and saves $x^{-(r_0-a)N}$. To bound its quotient, shift all exponents by their minimum. The resulting polynomial alternant divided by the Vandermonde is a Schur polynomial. On the bounded annulus of the $Z$-nodes, its modulus and the monomial prefactor are at most $C_h^{1+\sum |j|}$, for example by its tableau expansion at fixed $h$. An arbitrarily small loss in the positive mode costs absorbs these factors and sums the absolutely convergent determinant expansion. Thus the real saving per pair is at least

$$
(r_0-a)+\frac{a(D_\tau-a)}{D_\tau}
=r_0-\frac{a^2}{D_\tau}
\ \ge\ \frac{r_0}{1+a}-o(1).
\tag{3}
$$

If $D_\tau$ tends to infinity one may first use any fixed smaller bound for it. If $a\to0$, a disk of radius comparable to $|U|$ about a group node stays inside the annulus because the node is in a smaller bidisk. The normalized sections are bounded there, and Taylor alternation saves $r_0-a-o(1)$ per pair. If $a$ has positive limit, (2) and $r_0\le1/4$ bound $D_\tau-a$ away from zero. These cases justify the limiting argument uniformly: any sequence violating a fixed strict margin has a subsequence with convergent normalized coefficients, seed, height exponents and dyadic distance exponents. The bounded chart, rank and determinant arguments apply on that subsequence with the degrees fixed.

## From the determinant to eight-root rarity

Use rectangles of bidegree $(3k,2k)$. They have $h=(2r+3q)k+r+q-rq$ independent columns modulo the shifts of $F$, and $\ell=(3k-r+1)(2k-q+1)$ shifts. The integer clearing exponent is $kh$. On a full-rank tuple from a common smooth class modulo $p$, the exterior norm of the cleared, rescaled evaluation has lower bound $\gg p^N H^\ell$. The columns are the original bihomogeneous integer sections throughout; the node chart estimates only their real determinant. In a rank-deficient class a proper second equation gives $O_k(1)$ starts. The original source-wise prime list has bounded length and $O(p)$ smooth classes per prime. If an occurrence is crowded at $\rho$, then after removing the short windows some group has a full-rank class for $p\asymp x^{\rho-m-10^{-6}}$. Otherwise the polylogarithmic number of groups times $O_k(p)$, plus the short windows, is strictly below the crowding threshold. [Primitive minor and rank proof](regular-intervals-v1.md#how-the-primitive-equation-supplies-a-height-saving).

For $(2,2)$ take $k=10000$. Combining this lower bound with (3), absorbing the finite-degree and prime losses in the checked slack, gives the necessary condition

$$
\frac{r_0}{1+a}\le c,\qquad
c=m+\frac1{1000}-\frac3{25}\kappa.
\tag{4}
$$

The finite loss $kh/N-\rho+10^{-6}+\max(0,3/25-\ell/N)$ is less than $0.000645$. For $\tau=0$ the saving is $m$ itself, forcing $\kappa<1/100$. The existing low-height theorem pays such crowded occurrences. Since $r_0\ge m,a$, (4) implies on the other crowded occurrences

$$
\kappa\le\kappa_*(m)+o(1),\qquad
\kappa_*(m)=\frac{25}{3}\left(\frac1{1000}+\frac{m^2}{1+m}\right).
$$

Here $3/20<m\le3/16$ and $\kappa_*(3/16)<0.256$. Moreover $\kappa_*(m)/2<m-1/25$ throughout, by concavity of the difference and the two endpoint checks. This first height bound used no root catalogue.

Factor the primitive integral $f(v)=F(v^2,v^3)$ into primitive factors $g$ of degree $d_g$ and multiplicity $e_g$. Put $R=\sqrt A$ and $h_g=\log_x(\mathcal M(g(R\,\cdot))/R^{d_g/2})$. Both endpoints of $f$ are nonzero in the eight-root case. The nonzero integer leading or constant coefficient, according as $R\ge1$ or $R\le1$, gives $h_g\ge0$. Multiplicativity and the centered height give $\sum_g e_g h_g=\kappa+o(1)$. This uses the full cusp support at both endpoints and $\mathcal M(f(R\,\cdot))\asymp H R^5$.

An irreducible factor of multiplicity at least two has all its roots among the eight nearby ones: the two outer roots are simple. A root of multiplicity $e\ge4$ is rational unless the pattern is $(4,4)$. For a rational root $p_1/q_1$ with $\gcd(p_1,q_1)=1$, its centered factor height is $\max(|p_1|/\sqrt R,|q_1|\sqrt R)$. A dyadic height bound $x^b$ therefore gives $O(x^{2b})$ such roots in the box, including skew boxes. Both integer coefficient ranges have length bounded below when occupied. The normalized root is $p_1/(q_1R)$.

Charge a crowded occurrence if a source is within $O(x^{-2b-1/25})$ of one of these normalized rational roots in the corresponding height bin. For $e\ge4$, $2b\le\kappa_*(m)/2+o(1)<m-1/25$. The original interval grid and its bounded factor multiplicity give a total of

$$
O_\varepsilon\!\left(x^{2b+\varepsilon}
 (1+x^{m-2b-1/25})\right)
=O_\varepsilon(x^{m-1/25+\varepsilon})
$$

per box after summing the logarithmic bins. The $O(x^{-1})$ chart displacement fits inside these windows. Outside this payment a rational root of multiplicity $e\ge4$ has $t_i\le2h_g+1/25+o(1)$. In $(4,4)$ we may omit this catalogue test.

For the remaining arithmetic order the nearby distinct roots by decreasing $t_i$ and set $s_i=\sum_{j<i}e_j$. Integral discriminants and resultants give

$$
\sum_i e_i s_i t_i\ \le\ \sum_g e_g(10-e_g)h_g+o(1).
\tag{5}
$$

Indeed the product of normalized chordal differences within $g$ is $|\operatorname{Disc}(g)|^{1/2}x^{-(d_g-1)h_g}$, and between distinct $g,g'$ it is $|\operatorname{Res}(g,g')|x^{-d_{g'}h_g-d_g h_{g'}}$. Here each root is divided by $\max(1,|\beta|)$ in a pair denominator. The triangle inequality about the same source bounds each pair above by $O(x^{-\min(t_i,t_j)})$. Taking internal powers $e_g^2$ and cross powers $e_ge_{g'}$ yields (5); the outer simple roots have exponent $o(1)$. In particular, for any two roots of multiplicities $e,e'\ge3$, the farther root has exponent at most $\kappa/\min(e,e')+o(1)$. Such a pair consists of rational roots or the two conjugates of one quadratic. In the rational case their separation costs at most $h_g+h_{g'}$, and in the quadratic case it costs $h_g$. The common factor-height budget gives the assertion in both cases.

To finish, put $p_i=t_i/(1+a)$ and $b=\min(1,c/m)$. Equations (1) and (4) give $\sum e_i p_i=1+o(1)$, $p_i\le c+o(1)$ and $1/(1+a)\le b+o(1)$. Write $J=\sum_g e_g(e_g-1)h_g$. If $J\ge\kappa$, (5) bounds the normalized pair cost by $8\kappa b+o(1)$, and the rational-root cap is $b(1/25+2\kappa/e)+o(1)$. If $J<\kappa$, the pair budget is $9\kappa b+o(1)$ and the rational-root cap improves to $b(1/25+2\kappa/[e(e-1)])+o(1)$. In both cases the cap on a farther root of a pair of multiplicities at least three is $b\kappa/\min(e,e')+o(1)$.

The [exact certificate](check_nodal_intervals.py) exhausts these inequalities. Both $c$ and $\min(1,c/m)$ increase weakly with $m$, so one may relax to $m=3/16$. Split $0\le\kappa\le0.256$ into 256 intervals of length $1/1000$. Use the lower endpoint in $c$, the upper endpoint in all height allowances, and each of the 128 ordered compositions of eight. Intersect the caps with their prefix minima. Fill unit mass in order of increasing pair cost $s_i$, up to $e_i$ times the resulting cap. This minimizes the cost even if the other factor constraints are dropped. In the two branches together, 25,741 cases lack capacity and the other 39,795 exceed their budget. The minimum of the larger of the capacity deficit and cost excess is $95467/1875000>0$. Thus logarithmic and chart errors cannot create an additional crowded class. This proof uses just the usual integral discriminants and resultants; it also applies to low extra-prime overlap.

At balance $m=9/50$ and $m-1/25=7/50$. Across the boxes the crowded eight-root contribution in starts is $O_\varepsilon(X^{333/1400-1/25+\varepsilon})$ by the published per-occurrence cap. Light occurrences cost $O_\varepsilon(X^{\rho+\varepsilon})$. Joining the previously paid seven-root population gives the claimed $X^{\theta+\varepsilon}$ for all residual biquadratics.

## Transfers to higher bidegrees

For a uniformly nondegenerate node, (3) gives a saving per pair at least $m/(1+m)$ since $r_0\ge m,a$. With $2r+3q\ge12$ the limiting clearing cost in the $(3k,2k)$ rectangle is at most $1/6$. Choosing $k$ fixed sufficiently large for each final $\varepsilon$, then the prime scale, gives an exponent at most

$$
\max\!\left(\frac3{16},\ \frac16+\frac{(3/16)^2}{1+3/16},\ \frac{2041}{10800}\right)
=\frac{179}{912}<\rho .
$$

For a limiting nonzero gradient, or the two disks at $\tau=0$, the real saving is at least $m$. In particular this covers the small-cusp-norm branches of $(3,3)$ and $(4,2)$. In a normalized limit with vanishing cusp polynomial the limit is $(T^2-S^3)L$. In these two shapes $L$ is respectively at most linear in $T$ alone or $S$ alone. If $L$ vanishes at the positive seed, its derivative along the cusp is nonzero, giving transverse intersection and an invertible Hessian. Otherwise the curve is regular there. Compactness gives uniform constants for this dichotomy.

A second projection works even when the limit has more than two branches. Use the original interval seed $y$ and the new normal coordinate

$$
\eta=z+c_1(w-y)^6,\qquad c_1\in\{0,\ldots,q\}.
$$

Its full source width is $O(x^{-\omega})$ with $\omega=\min(1,6m)$. For the Taylor coefficient of $(w-y)^h z^b$ in a section, give the pair weight $h+6b$. At $y=1$ the jet of $S^iT^j$ is $\binom jb\binom{2i+3(j-b)}h$ when $j\ge b$, and zero otherwise. Dilation gives the same ranks at all positive $y$. The least cutoff $d$ at which the full jet map becomes injective is

| $(r,q)$ | $(2,2)$ | $(2,3)$ | $(3,2)$ | $(3,3)$ | $(4,2)$ | $(4,3)$ | $(5,2)$ | $(5,3)$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $d$ | 7 | 8 | 8 | 10 | 10 | 12 | 11 | 13 |

For some weight $l\le d$, the limiting section restricted to $\eta=0$ has a coefficient of $(w-y)^l$ that is a nonzero polynomial in $c_1$ of degree at most $q$. One of the indicated integers makes it nonzero. Choose a fixed small circle on which this limiting restriction has no zero and which encloses just the zero at the limiting seed, of multiplicity at most $d$. Uniform convergence and Rouché give a finite cover of degree at most $d$ for $\eta$ in a fixed disk, containing all assigned points. The circle and choice of $c_1$ persist on a neighborhood of the limiting coefficients and seed. A compactness argument makes the estimate uniform. Monic division by the local fibre polynomial and Taylor expansion in $\eta$ save $\omega\sum_{i=0}^{h-1}\lfloor i/d\rfloor$ for $h$ rows, as in the [finite-cover determinant](multisheet-integration-v1.md#uniform-normal-projection-and-determinant).

Use proper rectangles with one degree $q-1$ or $r-1$ and the other tending to infinity before choosing the fixed degree for $\varepsilon$. Their limiting clearing costs per pair are $\psi/q$ and $Q/r$. Thus the whole original box of this shape has an exponent at most

$$
\max\!\left(m,\ m+\min(\psi/q,Q/r)-\frac{\min(1,6m)}d\right)
\tag{6}
$$

with arbitrary positive slack. The checker verifies the jet ranks and maximizes the piecewise quadratics by endpoints and stationary points. For $(2,3)$ the maximum is $131/676$ at $\psi=6/13$ over the entire residual range. At $\psi=2/5$ the result for $(3,2)$ is $113/600$. Equation (6) applies individually to the other boxes. For a comparison across whole profile ranges, its worst exponents on $(3,2),(3,3),(4,2),(4,3),(5,2),(5,3)$ respectively are $11/48$, $16/75$, $111/490$, $767/3468$, $1476543/7040000$ and $2021/9386$. The $(r,q)$ ranges here include the original restriction $\psi\le197/500$ for $r\ge4$. Each of these six whole-range exponents exceeds $1/5$, even though individual boxes and the separate geometric guards can do better.

## What still prevents an unrestricted bound

A concrete unresolved test is the balanced $(3,3)$ family outside the previous guards and the uniformly nodal estimate. Its sixth-order projection yields $16/75>1/5$. Keeping the primitive height on square rectangles changes this to $16/75-\kappa/18$ on the non-inventory branch. It pays $\kappa>18(16/75-\theta)$ with a fixed positive margin. At $\kappa=1/5$ the resulting budget is still $91/450>1/5$.

There is an exact geometric reason that the biquadratic argument cannot simply be repeated here. Write $F_*$ for the lifted unit-scale eight-contact biquadratic. The bicubic polynomial

$$
F_*(S,T)\,(ST+5S-5T-1)
$$

has cusp contact order eleven, vanishing Hessian at $(1,1)$, and first nonzero sixth-weight jet of weight ten. The bilinear factor has order three on the cusp. This realizes the limiting jet obstruction for the sixth-order projection. The polynomial is reducible; these identities establish neither a crowded original occurrence nor a counterexample to the desired count. For comparison, the checker also verifies that the ordinary triple limit $(T-1)F_*$ in shape $(2,3)$ is covered by the tilted projection. The integral perturbations $N(T-1)F_*+1$ for $N\equiv1\bmod11$ have a squarefree degree-six discriminant in $T$ for the quadratic in $S$, hence are geometrically integral.

The other remaining populations are the higher-shape boxes for which (6), the preceding node or gradient estimates, and the existing norm, sheet and arithmetic guards do not reach the target. An aggregate bound of $O_\varepsilon(X^{\theta+\varepsilon})$ for those actual assigned starts would complete the unrestricted estimate. The written argument has a local self-audit and an exact finite replay. Independent mathematical review and Lean verification are outstanding.
