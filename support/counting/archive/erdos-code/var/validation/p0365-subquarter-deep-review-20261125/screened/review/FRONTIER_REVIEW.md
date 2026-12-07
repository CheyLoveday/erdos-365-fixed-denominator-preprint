# Degree, support and quotient frontiers for consecutive powerful numbers

## Scope

In the balanced profile $\psi=2/5,\ \sigma=0$, the kernel and square-root coordinate pairs both have projective height of order $x^{1/5}$. Bounded dyadic ratios give the same exponent. The initial angular exponent is $\mu_0=9/50$ and the prime exponent is $\theta-\mu$. The obstruction below concerns this profile. The separate complementary count holds over the whole profile range.

## Full rectangles

Normalize $s=a_0w^2,\ t=a_0^{3/2}(w^3+\beta)$ with $w=1+z,\ |z|\ll x^{-\mu},\ |\beta|\ll x^{-1}$. The Taylor row for a monomial $s^it^j$ at $(p,q)$ is
$$
J_{p,q;(i,j)}=\binom jq\binom{2i+3(j-q)}p,\qquad q\le j.
$$
The coefficient is zero for $q>j$. Each jet has weight $p\mu+q$. By multilinearity, the real saving $W$ is the minimum sum of the weights of jets giving a nonzero maximal minor. Distinct jet sets give linearly independent generalized evaluation alternants in all node variables. This weight is sharp in the enlarged real model. The smooth prime-class divisibility gives the lower modulus $p^{N}$ for $N=\binom h2$. Balanced denominator clearing costs $x^{h(a+b)/5}$. The zero-slack threshold is $\mu+[h(a+b)/5-W]/N$. For full rectangles the general clearing exponent is $h[a\psi/2+b(1/2-3\psi/4)]$, independent of $\sigma$.

Exact integer row reduction gives the following values. The two weight columns specify $W=\mu\sum p+\sum q$ at $\mu=9/50$.

| Rectangle | $h$ | $\sum p$ | $\sum q$ | Critical threshold |
|---|---:|---:|---:|---:|
| (3,1) | 8 | 21 | 1 | 333/1400 |
| (2,2) | 9 | 22 | 2 | 193/900 |
| (2,3) or (3,2) | 12 | 39 | 3 | 21/100 |
| (3,3) | 16 | 65 | 5 | 241/1200 |
| (2,4) or (4,2) | 15 | 61 | 4 | 548/2625 |
| (3,4) or (4,3) | 20 | 87 | 9 | 1877/9500 |
| (4,4) | 25 | 122 | 14 | 1451/7500 |
| (4,5) | 30 | 171 | 18 | 24/125 |
| (5,5) | 36 | 217 | 27 | 663/3500 |

The (3,4) and (4,3) determinants vanish in every smooth class for any critical-box exponent strictly above $1877/9500=0.197578947\ldots$. By continuity this holds in an open band about $2/5$ for any such fixed exponent. If an irreducible coarse factor $F$ supports more points than the fixed Bézout bound in a class, it divides both auxiliary polynomials. Both coordinate degrees are then at most three. The non-graph possibilities are (2,2), (2,3), (3,2) and (3,3).

For each inherited bidegree, using the four ordinary monomial staircases obtained by omitting multiples of a nonzero corner pivot in rectangles with each degree from 1 through 8 gives these exact scan minima. For (2,2) it gives $333/1400$. For (2,3), (3,2), and (3,3) it gives $548/2625$. The latter is reached using a rectangle with degree at most two in a coordinate in which $F$ has degree three; it therefore applies without a corner assumption. In general some curves have zero corner coefficients; a staircase using one of those corners is unavailable. This scan provides no general obstruction outside its specified search.

## A uniform sub-one-fifth reduction over the full profile range

Use both complete rectangles $(5,4)$ and $(6,3)$. Put $m=9\psi(1-3\psi/2)/8$, $h=(a+1)(b+1)$, $N=\binom h2$ and let $W_h(m)$ be the sum of the smallest $h$ distinct-pair weights $p m+q$ for nonnegative $p,q$. A pair is counted separately from another pair of the same weight. For every actual box and either rectangle the zero-slack comparison is sufficient at
$$
\theta\ge m+\{h[a\psi/2+b(1/2-3\psi/4)]-W_h(m)\}/N.
$$
This uses a superset of the available jets, so it is a rigorous upper bound on the sufficient threshold. Full rectangular symmetry cancels the kernel-ratio skew exactly up to bounded dyadic factors.

For all $0\le\psi\le2/3$, the respective right-hand sides have the following exact maxima.

| Rectangle | Maximum | Maximizing $\psi$ | Active jet sum |
|---|---:|---:|---:|
| (5,4) | 45769/229680 | 157/495 | $160m+20$ |
| (6,3) | 119743/598752 | 107/297 | $147m+17$ |
| (6,4) | 1871/9520 | 1/3 | $206m+26$ |
| (6,6) | 2311609/11712960 | 1147/3735 | $346m+47$ |

Here is a finite rational certificate procedure. Pure $q=0$ angular jets imply the largest selected weight is at most $(h-1)m$. When $m>0$ it suffices to use $0\le p<h$, $0\le q\le\lfloor(h-1)m\rfloor$. The order can change only at $m=r/s$, $1\le s<h$, $0\le r/s\le3/16$. Sort these crossings with the two endpoints, find each linear piece $P m+Q$ at its rational midpoint, and retain its pair $(P,Q)$. At breakpoints the tied choices have equal weight. By continuity the retained branches still give $W_h$ there. Since $W_h$ is the minimum over all such branches, the maximum over $\psi$ commutes with the maximum over branches of its negation. For each pair the numerator to maximize is
$$
hb/2-Q+[9(N-P)/8+h(2a-3b)/4]\psi-[27(N-P)/16]\psi^2.
$$
The endpoints and its valid stationary point are sufficient. The accompanying standard-library program performs only exact arithmetic and checks the stated rational values.

In particular choose the clean exponent $19999/100000=0.19999$, which exceeds the larger of the first two maxima by $2207/935550000>0$. Both determinant comparisons then have uniform strict gaps throughout the profile. The underlying coarse cover has $m\le3/16$, so a positive prime exponent and arbitrarily small coarse slack are available. Each selected coarse factor that exceeds either corresponding bidegree bound has a proper Bézout intersection with at least one secondary auxiliary curve in every assigned smooth residue class. The total for such classes is $O_\varepsilon(x^{0.19999+\varepsilon})$, including the inherited cover's singular-source and small-product payments. It follows that all remaining coarse factors can be taken of bidegree **at most (5,3)**. At the balanced critical profile, the smaller (3,4) and (4,3) rectangles further reduce this to **at most (3,3)**. These statements bound the complement of the specified source assignment, with that assignment frozen after slack parameters and coarse factor choices; they do not bound sources on the remaining components. The smaller exact exponent $119743/598752=1/5-37/2993760$ is valid for the complementary count with an arbitrary final epsilon by spending positive slack in that epsilon.

The exact jet matrix sharpens the same complementary count to
$$
\theta_{\rm comp}=\frac{792193}{3973536}=0.199367263817416\ldots
$$
with arbitrary final epsilon. For a rectangle $(a,b)$ the exact finite jet list is $0\le q\le b$, $0\le p\le2a+3b$. The only interior crossing candidates are $m=\Delta q/\Delta p$ with $1\le\Delta q\le b$ and $1\le\Delta p\le2a+3b$. For each midpoint use exact rational vector-matroid greedy, accumulating independent Taylor rows in increasing weight order, in place of the unrestricted cheapest-pair selection. The same quadratic maximization then applies. At the endpoints of intervals the minimum over exact basis weights is continuous. This produces:

| Rectangle | Exact-rank maximum | Maximizing $\psi$ | Active jet sum |
|---|---:|---:|---:|
| (5,4) | 8576/43065 | 94/297 | $171m+18$ |
| (6,3) | 792193/3973536 | 713/1971 | $159m+15$ |
| (5,3) | 25873/129168 | 121/351 | $120m+12$ |
| (6,4) | 11/56 | 1/3 | $217m+24$ |

To pass from the zero-slack exponent to the stated epsilon bound, choose the actual prime-cover exponent $\theta_{\rm comp}+\varepsilon/4$ and spend a sufficiently small coarse slack within this fixed positive gap. All branch weights are continuous Lipschitz functions of $m$ with fixed finite degree. The maximum coarse exponent $3/16$ leaves a uniform positive prime exponent. The selected class count is $O(MT)$ with $MT=x^{\theta_{\rm comp}+\varepsilon/4}$ up to the chosen coarse/prime slack; the remaining divisor and dyadic losses fit in the final epsilon.

### Graph payment and the exact remaining shapes

An irreducible factor with a constant coordinate is paid by the baseline fixed-ratio Pell/Thue bounds. If one coordinate has degree one and the other degree $1\le r\le5$, its points lie on a single rational graph. The baseline §§8–9 proof extends with constants depending only on $r$. The two relatively prime graph sections have polynomial height; evaluation gcd divides their full homogeneous resultant, which also has polynomial height. The norm pullback has degree $2r+3$ or $3r+2$, hence at most 17. Its two axis orders are at most 3 in the direct chart and 2 in the inverse chart. A pure power of a linear or quadratic would either violate these axis orders, or have full affine degree and nonzero constant coefficient. In the latter case the same polynomial abc argument gives $N\le2r+2$, contradicting $N=2r+3$ or $N=3r+2$ for $r\ge1$. Accordingly use a primitive irreducible full-degree factor of degree $3\le d\le17$ or two distinct low-degree factors as in the baseline. Stewart's primitive Thue bound on pp. 795–796 applies at every degree $d\ge3$ and, at fixed $d\le17$, the same divisor estimate absorbs $d^{\omega(|k|)}$ into $x^\varepsilon$. The level and multiplicity inventory is polynomial-height and uniform. This costs $O_\varepsilon(x^\varepsilon)$ on each such polynomial-height graph. The coarse degrees are fixed, so even direct charging once per interval and factor costs $O_\varepsilon(Mx^\varepsilon)$.

Thus, after freezing the assignments to intervals and irreducible coarse factors, the only possible unpaid shapes at the global complementary exponent are the eight bidegrees
$$
(2,2),(2,3),(3,2),(3,3),(4,2),(4,3),(5,2),(5,3).
$$
In the balanced open subinterval the list shortens to the first four, by the (3,4) and (4,3) comparisons. A source on multiple factors may be assigned to one deterministically; overcounting paid sources across factors is harmless. This is a selected complementary source count, not an estimate of the unrestricted counting function with that exponent.

### Restricted profiles for the remaining factors

One can make the profile cutoffs explicit at $\theta_{\rm comp}=792193/3973536$. The unrestricted-jet envelope already suffices for the following endpoint tests.

| Rectangle | Endpoint $\psi$ | Sufficient threshold | Direction of validity at $\theta_{\rm comp}$ |
|---|---:|---:|---|
| (5,1) | 51/200 | 2802757/14080000 | $\psi\le51/200$ |
| (1,4) | 463/1000 | 8971037/45000000 | $\psi\ge463/1000$ |
| (3,4) | 197/500 | 7969009/40000000 | $\psi\ge197/500$ |
| (4,3) | 197/500 | 150811171/760000000 | $\psi\ge197/500$ |

For the unrestricted first $h$ weights, the $k$th smallest is at most $(k-1)m$ by comparison with the first $k$ pure angular jets. Its angular order is therefore at most $k-1$ for $m>0$. Thus each active sum has $P\le N$, so $Nm-W_h(m)$ is nondecreasing. The derivative of $m$ has the sign of $1/3-\psi$. The row exponent $h[a\psi/2+b(1/2-3\psi/4)]$ increases in $\psi$ for (5,1) and decreases for the other three rectangles. This proves the indicated monotonicity on each displayed half-interval.

In the two exterior ranges the graph auxiliary relation itself pays all sources, with the same resultant/Thue argument and polynomial-height relation obtained by integral cofactors. In $197/500\le\psi<463/1000$, both of the last two rectangles apply, leaving only $(2,2),(2,3),(3,2),(3,3)$. In $51/200<\psi<197/500$, all eight inherited shapes remain possible by these estimates. The word “possible” records a missing upper bound from this argument and does not assert that any of those shapes occurs.

## An all-degree obstruction for independent-section determinants on inherited (2,2)

Fix an irreducible exact $(2,2)$ polynomial $F$. Let $L$ be a fixed rational vector space of polynomial sections of degrees at most $(a,b)$ whose restrictions to $F$ are independent, i.e. $L\cap(F)=0$. Put $h=\dim L\ge2,\ D=a+b,\ C=t^2-s^3$. For a generic positive cusp center, the enlarged real determinant envelope combined with the standard prime-class modulus and clearing by $d^a u^b$ cannot establish vanishing at $\theta\le1/5$ for any $\mu\ge9/50$. The section space may include arbitrary powers of the exact source binomial.

Set $V_i=L\cap(C^i)$, $t_i=\dim V_i$, and $r_i=t_i-t_{i+1}$. Stripping $C^i$ leaves sections of degrees at most $(a-3i,b-2i)$ still independent modulo $F$, since divisibility of a stripped section by $F$ implies divisibility of the original. For $r_i>0$,
$$
t_i\ \le H_F(a-3i,b-2i)\ \le 2(D-5i)+1.
$$
The restriction dimension for $A,B\ge0$ is
$$
H_F(A,B)=(A+1)(B+1)-(A-1)_+(B-1)_+ .
$$
It equals $2(A+B)$ when $A,B\ge1$. When an index is zero it equals the other index plus one. Thus $H_F(A,B)\le2(A+B)$ whenever $A+B>0$.

Choose an adapted basis of each $V_i/V_{i+1}$ and strip $C^i$. Its restrictions to $s=w^2,t=w^3$ are $r_i$ independent univariate polynomials, since the substitution kernel equals $(C)$. Their Wronskian vanishes at only finitely many centers in characteristic zero. With $t=w^3+\beta$ the coefficient of $\beta^i$ includes the common factor $(2w^3)^i$. Use the jets $(p,i)$ for $0\le p<r_i$ for each grade $i$. Their full minor is block triangular with nonzero diagonal Wronskians at a generic fixed positive center. It follows that the minimum nonzero wedge weight $W$ satisfies
$$
W\le W_*=\sum_i\left(i r_i+\mu\binom{r_i}{2}\right).
$$
Distinct row-monomial alternants prevent identical cancellation with different sets of jets. This is an upper bound on the best power saving extractable in the enlarged generic real model, rather than a lower bound for any actual source determinant.

Write $S=\sum_i r_i^2$, and use $\sum_i r_i t_i=(h^2+S)/2$. Then
$$
\begin{aligned}
\frac{hD}{5}-W_*&=\sum_i r_i\frac{D-5i}{5}-\frac{\mu}{2}(S-h)\\
&\ge\frac{h^2+S-2h}{20}-\frac{\mu}{2}(S-h),\\
\frac{hD}{5}-W_*-(1/5-\mu)\binom h2
&\ge(\mu/2-1/20)(h^2-S).
\end{aligned}
$$
For $\mu>1/10$ this is strictly positive if at least two grades occur. A single grade $i$ with $h\ge2$ implies $D-5i>0$. Now $h=t_i\le2(D-5i)$ and the stronger restriction dimension bound gives strictness as well. The raw power comparison therefore requires $\theta>1/5$. This covers fixed sparse monomial supports, arbitrary fixed polynomial section spaces and cusp-power sections using the evaluation $C=1/(d^3u^2)$.

The generic-center hypothesis concerns the fixed original curve $s=w^2,t=w^3$ before selecting the center. A Wronskian may vanish at an actual center, or become arithmetically small in a height-dependent construction. The argument gives no lower bound on the number of actual solutions, and imposes no obstruction on arithmetic height saturation, stronger divisibility, special real arcs, or other counting arguments. In the enlarged model the $h$ test rows need not lie on $F$; the role of $F$ here is to impose the section-space dimension bound. A refined real estimate using $F$ explicitly as a second analytic constraint falls outside this result.

## The exact signed error with an integer shell level

Even imposing $n\in[x,2x]\cap\mathbb Z$ and $t=s^{3/2}\sqrt{1+1/n}$ does not by itself improve the generic archimedean weight. For a fixed positive generic cusp center $w_0$, choose distinct $\tau_i\in(1,2)$ and angular nodes $w_i=w_0+x^{-\mu}\xi_i$, with $\xi_i$ in an open subinterval. Set $n_i=\lfloor\tau_ix\rfloor$. Then
$$
x\beta_i=x w_i^3(\sqrt{1+1/n_i}-1)\longrightarrow \frac{w_0^3}{2\tau_i}.
$$
The possible limiting pairs $(\xi_i,w_0^3/(2\tau_i))$ fill an open set in two dimensions. The initial determinant polynomial, a nonzero sum of independent alternants, is nonzero somewhere in this open set, even with all $\tau_i$ distinct. Therefore the generic minimum order is attained in this refined real model. Equivalently one may realize the resulting ratios and levels by positive real $d,u,b,v$ satisfying the exact source equation, using $d^3u^2=n/s^3$, $b=sd$, $v=tu$. This argument cannot produce the simultaneous integral canonical factors or the smooth prime-class conditions.

## Reproduction

Run `python frontier_exact.py` for the first table or `python frontier_exact.py --corner-limit 8` for the staircase search. The implementation uses exact integer elimination with row-content removal and rational weights, without a floating-point optimizer, random primes or third-party packages.

Run `python frontier_global_profile.py` for the uniform profile maxima.
