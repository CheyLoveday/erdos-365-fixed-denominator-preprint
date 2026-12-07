# Consecutive powerful numbers on regular auxiliary curves

Research note v1, 25 November 2026. This ordinary proof gives a bound for a specified part of the original source count. The unrestricted sub-$1/5$ estimate remains open.

## Result

Write $n=b^3u^2$, $n+1=d^3v^2$ in their unique positive canonical representations, with $b,d$ squarefree. Use the original dyadic shell $x\le n<2x$, box $b\asymp B$, $d\asymp E$, and the fixed assignment of a source to its angular interval and one irreducible factor $F$. An **occurrence** means that interval together with its assigned factor. Put

$$
A=B/E,\qquad BE=x^\psi,\qquad Q=1-3\psi/2,\qquad m=9\psi Q/8.
$$

The earlier complementary count has exponent $\rho=792193/3973536$. Its residual has $51/200<\psi<463/1000$ and eight possible bidegrees $(r,q)$ with $2\le r\le5$ and $2\le q\le3$. The original cover has $O(M)$ occurrences per box, where $M=\lceil x^{(1+\delta)m}\rceil$, with fixed positive slack chosen for the final error allowance. The factor degrees are bounded and the coefficient heights are polynomial in $x$. [Original cover](REPORT.md#3-common-notation-and-the-retained-counting-scheme) · [Complementary count and residual shapes](../archive/erdos-code/var/validation/p0365-subquarter-deep-review-20261125/screened/review/FRONTIER_REVIEW.md).

For primitive $F(s,t)=\sum c_{ij}s^it^j$ of exact bidegree $(r,q)$, set $S=s/A$, $T=t/A^{3/2}$ and define

$$
H_0=\max_{ij}|c_{ij}|A^{i+3j/2},\qquad
H=A^{-r/2-3q/4}H_0,\qquad
\Phi(S,T)=F(AS,A^{3/2}T)/H_0 .
$$

Call an occurrence regular at exponent $\tau$ if some assigned source satisfies $\max(|\Phi_S|,|\Phi_T|)\ge x^{-\tau}$. A single such source suffices for the whole occurrence. In the following table the bounds count original starts over the indicated occurrences, summed over boxes and shells up to $X$, with an arbitrary $+\varepsilon$ in each exponent.

| Included occurrences in the residual | Exponent |
| --- | --- |
| Exact $(2,2)$ with $H\le x^{1/40}$, at any gradient | $3/16$ |
| Exact $(2,2)$ regular at $\tau=1/500$ | $199/1000$ |
| Exact $(2,2)$ regular at the stronger threshold $\tau=1/2000$ | $79/400$ |
| The other seven bidegrees regular at $\tau=3/100$ | $59/300$ |

In particular the union of the first, second and fourth rows costs $O_\varepsilon(X^{199/1000+\varepsilon})$. Each source gives a unique pair of reduced ratios $(s,t)=(b/d,v/u)$, and those ratios recover $n=s^3/(t^2-s^3)$. Sources on a geometrically reducible, rationally irreducible factor are bounded per occurrence by intersection of distinct conjugate components. Exact singular points also have a bounded count per occurrence. In what follows we may take $F$ geometrically integral and count its nonsingular sources.

## A real branch through an assigned source

Both normalized coordinates stay in a fixed compact subset of the positive real axis. The interval condition and $T^2=S^3(1+1/n)$ put every assigned source within $O(M^{-1})$ of a regular source in both coordinates. Throughout the residual $m>1/8$, which exceeds every $\tau$ used here.

Take the coordinate of the larger partial as the dependent one. Write $g=\max(|\Phi_S|,|\Phi_T|)$ at the chosen source. All second derivatives are bounded on a fixed complex neighbourhood since the normalized coefficients have modulus at most one. In displacement coordinates $z,w$ for the free and dependent variables, compare $\Phi$ with $\partial_w\Phi\,w$ on $|w|=R$, $|z|\le c'R$, $R=c\min(1,g)$. The perturbation is bounded by $g|z|+C(|z|+R)^2<gR$ for fixed sufficiently small $c,c'$. Rouché's theorem gives exactly one root, counted with multiplicity, in the $w$-disc for each $z$. It is simple and varies holomorphically. The disc in the free coordinate has radius $\gg x^{-\tau}$, and every assigned source lies on this graph.

For $h$ monomials of fixed bidegrees in $S,T$, their restrictions to this disc are bounded holomorphic functions. Their evaluation determinant on any $h$ assigned points is

$$
O_k\big((x^\tau/M)^{h(h-1)/2}\big).
$$

Indeed, expand in the free coordinate divided by the disc radius, shrinking the disc by a fixed factor for Cauchy's estimate. Nonzero alternating terms use distinct nonnegative powers with sum at least $0+1+\cdots+(h-1)$. The tail is bounded by a convergent geometric series. Repeated parameter nodes give a zero determinant.

## How the primitive equation supplies a height saving

Coefficient-sensitive determinant estimates for plane curves go back at least to Ellenberg and Venkatesh. Here the coefficient lattice consists of all shifts of the same interval factor, and the archimedean estimate uses its actual branch. [Ellenberg and Venkatesh, §2](https://people.math.wisc.edu/~ellenberg/2d-delta-refereed.pdf).

Fix a positive integer $k$ sufficiently large for the degree of $F$. Use all columns of bidegree $(a,c)=(3k,2k)$. They take integer values $b^i d^{a-i}v^j u^{c-j}$ on a source. The monomial multiples of $F$ inside this rectangle form an integer coefficient matrix $U$ with one row for each shift. Put

$$
\ell=(a-r+1)(c-q+1),\qquad
h=(a+1)(c+1)-\ell=(2r+3q)k+r+q-rq,\qquad N=\binom h2 .
$$

The shift rows are independent modulo every prime. Indeed, a primitive $F$ reduces to a nonzero polynomial at each prime, and multiplication by it is injective in the polynomial ring over the residue field. Consequently the maximal minors of $U$ have greatest common divisor one.

Let $D$ be diagonal with entries $A^{i-a/2+(3/2)(j-c/2)}$ over the full rectangle. Its determinant is one. In $UD$, each row is a shift of the coefficient vector $\big(c_{ij}A^{i-r/2+(3/2)(j-q/2)}\big)$, times its centered shift weight. These shift weights multiply to one over the entire shift rectangle. After dividing that coefficient vector by $H$, the norm of the exterior product of the shift rows has a positive minimum. The normalized coefficient vectors form a compact set and multiplication by each nonzero real polynomial is injective. Thus $\|\bigwedge^\ell(UD)\|\gg_k H^\ell$.

Take $h$ independent integer evaluation rows $V$ from a common smooth residue class modulo $p$ in the same occurrence. Their row space is the orthogonal complement of the row space of $U$. Their vector of maximal minors is therefore an integer multiple $\lambda$ of the signed complementary-minor vector of $U$. Integrality of $\lambda$ follows from the gcd-one assertion. Every evaluation minor is divisible by $p^N$. The polynomial implicit recurrence over $\mathbb Z/p^N\mathbb Z$ and the monic Vandermonde argument in the published proof apply to any $h$ fixed monomials. Hence $p^N\mid\lambda$. Diagonal rescaling by $D^{-1}$ on the evaluation rows scales complementary minors by $D$ on the shift rows. This gives

$$
\big\|\bigwedge^h(VD^{-1})\big\|\gg_k p^N H^\ell .
$$

The rescaled rows have entries $d^a u^c A^{a/2+3c/4}S^iT^j$. Their common scalar on each row is $\asymp_k x^k$, since $3\psi+2Q=2$. Applying the real branch estimate to every maximal minor gives the necessary inequality for full rank

$$
p^NH^\ell\ll_k x^{kh}(x^\tau/M)^N. \tag{1}
$$

If the class has rank less than $h$, its rational kernel contains a polynomial outside the $\ell$-dimensional space of multiples of $F$. Bézout bounds the intersection uniformly for fixed $k$. Thus each such class contributes $O_k(1)$ original starts. The bounded list of good primes is assigned source by source, and a fixed prime has $O(p)$ smooth labels per occurrence. These statements use the original polynomial-height witnesses for $F$. [Good primes and smooth-class divisibility, §§5–6](../published/v1.0.3-preprint/source/MANUSCRIPT.md#5-a-source-wise-bounded-union-of-good-primes).

For $H\ge x^\kappa$, take primes of size $\asymp x^\theta/M$ with a fixed positive power lower bound. Equation (1) precludes full rank whenever

$$
\theta>\frac{2k}{h-1}+\tau-\kappa\frac{\ell}{N}.
$$

Choose $\theta>3/16$ with a strict margin after the coarse slack. Summing the class counts over $O(M)$ occurrences costs $O(x^\theta)$ per box. For any prescribed final $\varepsilon>0$ one can select a fixed $k$ before the height $x$ grows, then choose the cover and prime slacks within that allowance.

For $(2,2)$ one has $h=10k$ and $\ell/N\to3/25$. With $\kappa=1/40$ the limiting threshold is $1/5+\tau-3/1000$. It equals $199/1000$ at $\tau=1/500$ and $79/400$ at $\tau=1/2000$. Both exceed $3/16$. For example at $k=100$ the threshold for $\tau=1/500$ is already $3980459/19980000<\rho$.

For all seven other bidegrees, $2r+3q\ge12$ and $H\ge1$. For the latter fact the largest occupied weight $i+3j/2$ is at least $\max(r,3q/2)$ by exact degree. The smallest is at most $\min(r,3q/2)$ because an irreducible non-coordinate factor has terms at both $i=0$ and $j=0$. This brackets the centered weight, and a nonzero integer coefficient has absolute value at least one. Taking $\kappa=0$ in (1) gives a limiting threshold at most $1/6+3/100=59/300$. The dyadic sums and logarithmic losses are absorbed in the final $\varepsilon$.

## Small-height biquadratics, including small gradients

Set $\kappa=1/40$ and use the original $H\le x^\kappa$. The following estimates specialize the archived coefficient and root bounds. [Small-height arguments, §§2–6](../archive/erdos-code/var/validation/p0365-subquarter-deep-review-20261125/screened/review/SMALL_HEIGHT_REVIEW.md).

* If either opposite corner $c_{00},c_{22}$ vanishes, the graph count in §4 costs $O_\varepsilon(x^{7\kappa+\varepsilon})$ per box. Here $A=x^\sigma$ and $|\sigma|\le2\kappa$ by the leading and constant $t$ coefficient weights. Its two source inequalities $1/2-3\psi/4>\kappa+\sigma/4$ and $\psi/2>\kappa+\sigma$ hold with fixed margins in both orientations over the stated profile. For example, with $c_{22}=0$, reducing the source equation for $F$ modulo $u$ and $d$ makes $(c_{12}s+c_{02})(c_{21}t+c_{20})$ an integer of size $O(x^{2\kappa})$. The coefficient inventory and the degree-one graph and ruling estimates pay these integer levels.
* For $c_{00}c_{22}\ne0$, take a nearest complex root to $y=\sqrt{s/A}$ of $F(Ay^2,A^{3/2}y^3)$. For a simple or double root the relative window exponents from §6 are $1-9\kappa=31/40$ and $(1-4\kappa)/2=9/20$, respectively. There are $O(1)$ such windows per curve. Distinct reduced $s$ values have normalized spacing $\gg x^{-\psi}$. Distinct reduced $t$ values have normalized spacing $\gg x^{-Q}$. The cusp identity puts $t$ in a relative window of the same width up to $O(x^{-1})$. Since $\min(\psi,Q)\le2/5$, either window contains $O(1)$ values of one projection, each with at most two partners on $F$. These sources cost $O(M)$ per box.
* For a root of multiplicity at least three, §6 gives $O(x^{4\kappa/3})$ possible centers over the box and width $O(x^{-1/8})$ at each. The centers come from integral irreducible factors of the cusp polynomial and are shared across different $F$. Each window meets $O(1+Mx^{-1/8})$ original intervals. The published graph argument costs $O_\varepsilon(x^{333/1400+\varepsilon}/M)$ per original interval for this profile. Since $m>1/8$, the resulting exponent is $333/1400+1/30-1/8=307/2100$. [Published interval inventory](../published/v1.0.3-preprint/source/MANUSCRIPT.md#11-conservative-interval-and-box-inventory).

The three costs are all at most $O_\varepsilon(x^{3/16+\varepsilon})$.

## Two integer derivatives on the remaining smooth biquadratics

For a smooth projective $(2,2)$ curve and an assigned source, define

$$
Y_t=d^2F_t(b/d,v/u),\qquad Y_s=u^2F_s(b/d,v/u).
$$

Both are integers. For example, homogenize the coefficients of the vertical quadratic in $b,d$ and call their values $a_0,b_0,c_0$. The identity $a_0v^2+b_0vu+c_0u^2=0$ and $\gcd(u,v)=1$ give $u\mid a_0$, so $Y_t=2a_0v/u+b_0$ is integral. Squaring gives $Y_t^2=\Delta_t(b,d)$, where $\Delta_t$ is the homogeneous quartic discriminant of that quadratic. Interchanging the two projections gives $Y_s^2=\Delta_s(v,u)$.

Each projection is a separable double cover of $\mathbb P^1$ by a smooth genus-one curve. There is no entire fibre in $F$. Riemann–Hurwitz gives four distinct branch values in characteristic zero, so the degree-four homogeneous discriminant is separable, including the point at infinity. For fixed $0<|Y|\le R$ the corresponding equation is a primitive binary quartic Thue equation at level $Y^2$ after allowing for the content of the form. Divide out that content if it divides the level and use a unimodular change if needed to give full affine degree. Stewart's uniform bound gives $O_\varepsilon(x^\varepsilon)$ primitive pairs per level for polynomially bounded $R$. At $Y=0$ there are at most four rational projection values and each fibre has at most two partners. Consequently $\min(|Y_s|,|Y_t|)\le R$ costs $O_\varepsilon((1+R)x^\varepsilon)$ per occurrence. This counts both orientations and needs no bound on the rank of the elliptic curve. [Stewart, pp. 795–796](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s0894-0347-1991-1119199-x_0.pdf).

Taking $R=x^{\rho-m}$ pays this subset at $\rho$ on the original cover. The exact rescalings are $Y_t=d^2 A H\Phi_T$ and $Y_s=u^2 A^{3/2}H\Phi_S$. The factors $d^2A$ and $u^2A^{3/2}$ have orders $x^\psi$ and $x^Q$, respectively. At balance both have order $x^{2/5}$, whereas the integer cutoff is $x^{\rho-9/50}$, about $x^{0.01937}$. This is the gap between the two derivative estimates.

## The open count

Retain the archived complement and discard the populations counted above. Every remaining occurrence has both normalized partials below its threshold at every assigned source. A remaining $(2,2)$ occurrence has $H>x^{1/40}$. On a smooth such component each surviving source also has both integer derivatives larger than $x^{\rho-m}$ in absolute value.

An occurrence containing at most $x^{\rho-m}$ remaining sources contributes to an aggregate $O_\varepsilon(x^{\rho+\varepsilon})$. A sufficient estimate for the others, in each residual box with the same original assignment, is

$$
\#\{\text{occurrences with more than }x^{\rho-m}\text{ remaining sources}\}
\ll_\varepsilon x^{m-1/25+\varepsilon}.
$$

Indeed the published per-occurrence bound then gives exponent $333/1400-1/25=277/1400<\rho$. The displayed rarity estimate is open. Smoothness only gives a nonzero gradient at a smooth source. A uniform lower bound for its normalized magnitude would require additional arithmetic. This note supplies an ordinary proof for the indicated sectors, with a self-audit and exact arithmetic checks. Independent review and Lean verification of the new argument are outstanding.

The exact checks included all eight bidegrees at $k=100$ and all 495 complementary minors of the $(3,2)$ rectangle on the control curve $t=s^2$ with nodes $s=1+3j$, $0\le j<8$. For a control with four nonunit factors, $(b,d,u,v)=(23,2,48671,1898091)$ gives $n=28821995554247$. With $Z=ds-b$, $W=ut-v$ and $F=7(Z^2+1)W^2+7Z^2+Z+W$, the two square-discriminant identities give $Y_t=194684$ and $Y_s=4737732482$. These controls check the arithmetic of the formulas.
