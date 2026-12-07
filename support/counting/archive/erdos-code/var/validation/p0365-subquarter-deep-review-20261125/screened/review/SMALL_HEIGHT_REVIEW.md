# Small weighted height on inherited exact (2,2) curves

## 1. Basic catalogue and uniform curve theorem

Write A=B/E=x^σ and H=H_A(F). Swapping (b,d) and (u,v) simultaneously is allowed in estimates of this section. It replaces the equation's right side by −1 and F by s²t²F(1/s,1/t), preserves H, and sends σ to −σ. Thus take σ≥0. Exact t-degree 2 forces some c_i2≠0 of weight at least 1/2, whence H≥A^{1/2}. Reversal proves H≥max(A,A^{-1})^{1/2}. The coefficient exponents are κ+(5−k)σ/2 for k in I={0,2,3,4,5,6,7,8,10}, indexed by k=2i+3j. Truncating negative exponents to zero bounds the logarithmic catalogue; convexity on 0≤σ≤2κ gives 16κ. Count once per dyadic box. Exact bihomogenization has no coordinate-at-infinity factor, since each coordinate has its claimed degree. Its Segre divisor has degree (1,1)·(2,2)=4; the four integral Segre coordinates have gcd gcd(b,d)gcd(u,v)=1 and give an injection. Its naive height is ≪x^{1/2−ψ/4+5|σ|/4}. Walsh, *Bounded rational points on curves*, Theorem 1.1, p. 1, https://arxiv.org/pdf/1308.0574, proves uniform O_{d,n}(N^{2/d}) on irreducible degree-d projective curves in P^{n+1} over Q, with no coefficient or genus dependence. Thus the original exponent 1/4−ψ/8+69κ/4 follows. Alternatively on a Q-irreducible geometrically reducible curve, every rational point lies in two distinct conjugate components, giving a degree-uniform constant by Bézout.

## 2. Height-independent real concentration

Let y=(s/A)^{1/2}, in [1/√2,√2]. Put q(y)=A^{-5/2}F(Ay²,A^{3/2}y³)/H. The coefficients on the nine distinct powers I have sup norm one. At every actual source, t=A^{3/2}y³(1+O(x^{-1})) with absolute constants (also after reversal), so |q(y)|≪x^{-1} by the coefficient bounds. The family of these normalized polynomials is compact. At every y in a fixed compact neighborhood of this range, the 9×9 ordinary derivative value matrix through order eight is invertible: in Euler derivatives y d/dy it equals a diagonal matrix of nonzero powers times the Vandermonde in the nine exponents. Therefore max_{0≤j≤8}|q^(j)(y)|≥c>0 uniformly, and derivatives to order nine are uniformly bounded. A fixed finite subdivision into small overlapping intervals ensures that on each interval one derivative of some order j≤8 has absolute value ≥c/2, by applying this conclusion at its midpoint. On a component of the sublevel set |q|≤η, j+1 equally spaced samples in an interval portion of length L bound the absolute j-th forward difference by 2^jη; the repeated mean value theorem lower bounds it by (c/2)(L/j)^j when j≥1. The j=0 pieces are empty once η<c/2. The degree-10 boundary equations q=±η have ≤20 roots total unless q is constant, a case directly handled. Thus all the sources on every F lie in O(1) intervals of normalized y (equivalently s/A) of length O(x^{-1/8}). Constants do not depend on F,H,A or x. A curve with only r allowed nonzero slots admits the same proof with 1/(r−1).

## 3. Graph determinant on a known curve

An interval of relative width O(x^{-μ}) is covered by O(1) standard relative intervals of width x^{-μ}. No coarse-producer restriction on μ applies if F is already fixed. In a class of sources smooth modulo the same prime p, the graph rectangle (r,1) or (1,r) has h=2r+2 columns. The baseline §6 monic Vandermonde proof gives p^{h(h−1)/2} dividing every h-row minor. Its archimedean factor in the direct chart is x^{W_D}, W_D=(r+1)(rψ+1−3ψ/2); in the inverse chart W_I=(r+1)(r(1−3ψ/2)+ψ). Indeed the per-column scales after cancellation give overall (BE)^{r(r+1)}(UV)^{r+1} or (BE)^{r+1}(UV)^{r(r+1)}. The relative determinant has terms ≪x^{-k−a_k μ}, a_k=C(h−k,2)+C(k,2), 0≤k≤r+1, by alternating Vandermondes within the two perturbation groups, as in baseline §6. Consequently set
$$
 p_r(μ,ψ)=\max\{0,\max_{0≤k≤r+1}(\min(W_D,W_I)-k-a_kμ)/\binom{h}{2}\}.
$$
For fixed slack use baseline §5's bounded prime list at T=x^{p_r+δ}, since F has polynomial height and its nonsingular sources' witnesses have polynomial size independent of F. Singular sources on each irreducible F cost O(1) by differentiation and Bézout, using rational irreducibility or its bounded geometrically reducible exception. A chosen class has rank<h by the real/modular comparison, so admits a nonzero graph relation. An exact irreducible (2,2) curve cannot divide a (r,1) or (1,r) relation; the proper intersection is bounded in terms of r alone. No arithmetic theorem on graphs of degree r is needed in this known-curve application.

For r=4, h=10, at μ=1/8 the minimum of k+a_k/8 (k=0,...,5) is 11/2. The minimum of 5+25ψ/2 and 20−25ψ is at most 10, with equality at ψ=2/5. So at most O(x^{1/10+ε}) actual sources on each known curve, UNIFORMLY in skew and ψ and in polynomially bounded height. This beats Walsh for these particular sources. The per-curve exponent on narrower windows is p_r(μ,ψ); choose the smaller available r. If re-covering an original window exponent λ using μ>λ, include x^{μ−λ} intervals. Since p_r is nonincreasing with slopes ≥−1, the minimum of (μ−λ)_++p_r(μ,ψ) is attained at μ=λ (for fixed r).

## 4. The sparse corners reduce to graphs

This argument holds in BOTH orientations; in particular an absent lower-left coefficient is handled by inversion even if that leaves A<1. First suppose c22=0. Clearing d²u²F(b/d,v/u) mod u and mod d, respectively, using gcd(u,dv)=gcd(d,bu)=1, gives
$$
 u\mid c_{12} b+c_{02} d, \qquad d\mid c_{21}v+c_{20}u.
$$
Therefore K=(c12 s+c02)(c21 t+c20) is an integer, possibly zero. The two factors are ≪x^κ A^{-1/2} and ≪x^κ A^{1/2}, so |K|≪x^{2κ}. If c12=0 then exact t-degree forces c02≠0 and u divides c02. If c21=0 then exact s-degree forces c20≠0 and d divides c20. In the critical boxes both are impossible whenever
$$
 1/2−3ψ/4>κ+σ/4, \qquad ψ/2>κ+σ
$$
respectively, with a fixed margin (dyadic constants are harmless). In fact only one nonconstant factor is required, provided the other is nonzero. Thus each choice of four coefficients and K gives a nonzero (1,1) graph/ruling. The baseline's degree-one graph/ruling count is O_ε(x^ε). At a fixed oriented σ the four coefficient catalogue has exponent at most the sum of positive parts of κ−3σ/2, κ−σ/2, κ−σ, κ+σ/2. If σ≥0 and c12,c21≠0 then σ≤2κ/3 and all four are nonnegative, giving 6κ−5σ/2 after paying K. The opposite orientation may have negative σ; for |σ|≤2κ/5 its total is at most 7κ. If working across all signs, first orient σ≥0. If σ>2κ/5 then c22=0 and the preceding positive-skew bound applies. Inside |σ|≤2κ/5, both corner-zero families cost at most x^{7κ+ε} by orienting the missing corner upward. Alternatively all sparse curves cost at most min(x^{m0+ε},x^{catalogue}) times x^{1/10+ε} using the original distinct coarse factors. At σ>2κ/3 no sources exist in this regime, since c12,c22 are forced zero but u divides c02. The remaining dense-corner case has c00 c22≠0, |σ|≤2κ/5 and catalogue x^{9κ}.

## 5. Worked coarse-reduction consequence

At κ=1/72, sections 2–4 alone bound dense curves by x^{9κ+1/10+ε}=x^{9/40+ε} and sparse sources by x^{7κ+ε} in the critical boxes. This certified easy bound can substitute in the outer five-profile/cofactor optimization immediately. The stronger local-root calculations are separate below.

## 6. Nearest-root refinement for dense corners

A stronger consequence for κ=9/100 requires only dense c00 c22≠0; the signed eight-row expansion forces exactly this when K<g. The following proof uses only integer nonzero discriminants/resultants and explicitly controls the skew. Set R=A^{1/2}≥1 after reversal, define the *unnormalized* integer polynomial Q(w)=F(w²,w³) of degree 10, and u(y)=Q(Ry). At source y one has |u(y)|≪x^{κ−1}R^5; the Mahler measure M(u) is ≪x^κ R^5 since all its coefficients satisfy that bound. Here M(P)=|lc(P)|∏max(1,|z_i|) over roots. The coefficient bound M(P)≤(∑|c(P)|²)^{1/2} for fixed degree follows from Jensen's formula and the log/arithmetic mean inequality on the unit circle; conversely every coefficient is at most 2^{deg P}M(P). It is multiplicative.

Let δ be the distance to the nearest complex root β of u (choose arbitrarily in a tie). The normalized polynomial of §2 satisfies |q^(j)(y)|≤j! binom(10,j)|q(y)|δ^{-j}, by differentiating the root product. Together with the same Wronskian lower bound this gives δ≪x^{-1/8}. At a literal root take δ=0. This centers each source's small interval on the real part of its *own nearest complex root*, as required when sharing intervals across F.

Write α=Rβ, let e be its multiplicity, and let g be its primitive integral minimal polynomial of degree d. By Gauss's lemma Q=g^e L with integral nonzero L, l=deg L=10−ed, gcd(g,L)=1. Write g_R(z)=g(Rz), L_R(z)=L(Rz), N_g=M(g_R)/R^d≥1 and N_L=M(L_R)/R^l≥1. Then N_g^e N_L≪x^κ R^{-5}. Since y is contained in a fixed compact interval and β within O(x^{-1/8}), max(1,|β|) is bounded absolutely.

For e=1 or 2 we show the stronger bound
$$
 δ^e \ll x^{-1+(10/e-1)κ}.
$$
First the discriminant of g_R has absolute square root at least R^{d(d−1)/2}, by scaling and the nonzero integral discriminant of g. Splitting the product of pair differences into those involving β and those that do not gives
$$
 |g_R'(β)| \gg R^{d(d-1)/2} M(g_R)^{-(d-2)}.
$$
Indeed bound |z_i−z_j|≤2max(1,|z_i|)max(1,|z_j|) for pairs excluding β; the omitted bounded factor max(1,|β|)^{d−2} is harmless. When d=1 this formula holds since |g_R'|=M(g_R)/max(1,|β|). The scaled resultant of g_R and L_R has absolute value at least R^{dl}, by the integral nonzero value for g,L. The same product estimate applied to its factors over the conjugates other than β shows
$$
 |L_R(β)|\gg R^{dl} M(g_R)^{-l} M(L_R)^{-(d-1)} .
$$
If l=0, retain the exact factor |L_R(β)|=|L|≥1. The implicit constants depend only on degree. The choice of a nearest root yields |u(y)|≥c δ^e |g_R'(β)|^e |L_R(β)|, since |y−β'|≥|β−β'|/2 for every other root β'.

Put q=10/e (an integer for e=1,2). When l>0 one has d≤q−1. Multiplying the previous two bounds, the powers of N_g and N_L have exponents −e(q−2) and −(d−1), giving a lower bound (N_g^e N_L)^{−(q−2)} since N_L≥1. When l=0, d=q and the explicit constant factor gives this same lower bound. The remaining power of R is
$$
 T=e d(3-d)/2-(10-ed)(d-1).
$$
For l=0 this formula also follows directly from the derivative with no extra R loss. One has T−e q(3−q)/2 = e(d−q)(d−q+1)/2≥0 for integer d≤q. Since eq=10, this gives T+5(q−2)≥5. Consequently |g_R'(β)|^e |L_R(β)| ≫ x^{−(q−2)κ}R^5, proving the stated width.

Each simple-root F thus occupies O(1) intervals of relative width x^{−(1−9κ)}, and each double-root F gives O(1) intervals of relative width x^{−(1−4κ)/2}. Sum each stratum over the original distinct inherited F, bounded by O(M) per box with constant coarse degree. Use §3 to get exponent m0+p_3(1−9κ,ψ) and m0+p_3((1−4κ)/2,ψ) respectively. Original source factor multiplicities are harmless; any multiple count increases only an upper bound. Denominator-dyadic and coarse-slack losses are absorbed in ε.

For e≥3 all F with the same g can share a window about Re(α)/R. In fact there are O(x^{(d+1)κ/e}) choices of g. To see this, M(g_R)^e≪x^κ R^{5−l} because M(L_R)≥R^l. Hence the coefficient of z^i in g is ≪x^{κ/e}R^{(5−l)/e−i}. All coefficient range sizes are bounded below by an absolute positive constant since this holds for the nonzero leading coefficient and R≥1. Multiplying the d+1 ranges gives the additional factor R^{(d+1)(ed/2−5)/e}≤1. Because d≤floor(10/e), (d+1)/e≤4/3. The universal nearest-root bound therefore covers all such source parameters by O(x^{4κ/3}) real windows of relative width O(x^{-1/8}), regardless of F. Each hits O(1+M x^{-1/8}) original coarse grid intervals. On each original interval directly apply the baseline original graph-class counting proof with its own full-box prime exponent; it costs O(x^{p_3(m0,ψ)+ε}) per original interval. Thus, on the critical band m0>1/8, the whole repeated (e≥3) sector costs at most
$$
 x^{4κ/3+m_0+p_3(m_0,ψ)-1/8+ε}.
$$
At κ=.09 this is ≤x^{333/1400−1/200+ε}=x^{.232857143...+ε} using the baseline envelope. At κ=.09 the double-root rate is m0 since p_3(.32,ψ)=0 (W≤6.4) and the simple-root rate is m0+p_3(.19,ψ). These are absolute coefficient-uniform arithmetic bounds on the indicated actual inherited families.

## 7. Independent audit of the complementary-product model inventory

In the signed cofactor note, multiplication at index e and 10−e cancels the interval-start power exactly. The small remainder is x^{2K−min(μ,2g)}; uniform strict negativity is required. Integral linear functionals on complementary products then vanish, yielding the fixed rational plane. Its two vectors have nonconstant coordinate ratio, including at e=0 vs e=5, since l_e/k_e is a nonconstant symmetric quadratic. Hence fixing c5 (only O(x^K) choices) and X0, with O(1+x^{2K−g}) choices given c5, determines all complementary products exactly. The signed expansion forces every c_e nonzero when K<g with fixed margin: H_A≥1 and comparable A/a imply the leading L is bounded away from zero. Uniform divisor bounds apply to products O(x^{2K}). Thus the inventory x^{K+max(0,2K−g)+ε} counts all models actually emitted by any rank-eight slot in the box in one common catalogue. Rank≤7 and singular points of the original factors are charged separately. Applying §3 with r4 at 1/8 globally to each model in this inventory does not require assigning new curves to its original coarse slots. No iteration over empty or non-emitted candidate curves is needed; a superset with the stated size also suffices.

## 8. All inherited curves through weighted root clusters, κ=13/100

This section is independent of the signed cofactor shape, the tangent classification and §§6–7. It applies to **every** inherited primitive irreducible exact (2,2) curve F with H_A(F)≤x^{13/100}. It uses only the unsigned coefficient bound from the eight-row argument when applied to an actual rank-eight class. All estimates have constants depending only on fixed degrees and coarse slack. Orient by simultaneous reversal so σ≥0. The original interval grid is always assessed in the original s-coordinate; inversion sends relative windows of size O(x^{-λ}) in a fixed dyadic ratio range to relative windows of this same size.

### 8.1 Support and normalisation

Take ψ within a compact band where 1/2−3ψ/4>3κ/2, with margin. On sources in a dyadic shell, u≍x^{1/2−3ψ/4−3σ/4} and v≍x^{1/2−3ψ/4+3σ/4} with uniform constants after reversal. If c22=c12=0, exact t-degree forces its leading coefficient c02≠0, and clearing modulo u gives u|c02; yet |c02|≤x^{κ−σ/2}. This is impossible because σ≤2κ. If c00=c10=0, irreducibility excludes a factor t so c20≠0. Clearing modulo v gives v|c20 because gcd(v,bu)=1, while |c20|≤x^{κ+σ/2} is too small. Therefore the minimal and maximal exponents of P(w)=F(w²,w³) satisfy a∈{0,2}, b∈{8,10}. Nonzero coefficient at b implies 0≤σ≤2κ/(b−5).

Let D=b−a, c=5−a, R=x^{σ/2} and Q(w)=P(w)/w^a. Thus Q is integral with nonzero leading and constant terms. The source y=√(s/A) is contained in a fixed compact positive interval, say [1/√2,√2]. Write Q_R(z)=Q(Rz). The maximum coefficient norm of Q_R equals H_A(F)R^c. Fixed-degree coefficient–Mahler bounds and the source identity show
$$
 M(Q_R)\ll x^κR^c, \qquad |Q_R(y)|\ll M(Q_R)x^{-1}.
$$
See §§2,6 for the relative error and the elementary Mahler identities. If Q_R(y)=0 the source lies exactly at a center and is admitted by the following dichotomy.

### 8.2 Weighted discriminant bound including repeated roots

Let β_j be the distinct complex roots of Q_R and e_j their multiplicities. Write H_j=max(1,|β_j|), r_j=min(1,|y−β_j|/H_j), and t_j=−log_x r_j. Order so t_1≥t_2≥…. Put s_j=Σ_{i<j} e_i. The product formula for the values of Q_R gives
$$
 \sum e_jt_j\ge 1-O(1/\log x).
$$
For each pair, |β_i−β_j|/(H_i H_j) ≪ max(r_i,r_j), by the triangle inequality when neither distance is truncated and by |β_i−β_j|≤2H_iH_j otherwise. Thus the product of all these pair quantities to powers e_ie_j is at most O(1)x^{-Σ e_js_j t_j}.

For its opposite bound write Q=m∏ g^{e(g)} over its distinct primitive irreducible factors. For roots of one factor, the square root of the absolute discriminant of g(Rz) gains R^{d(d−1)/2}, d=deg g, over the nonzero integral discriminant bound. For roots of different g,h, the absolute resultant for g(Rz),h(Rz) gains R^{deg g deg h} over the nonzero integral resultant. Multiplying with powers e(g)^2 and e(g)e(h), respectively, cancels every leading coefficient against its contribution in the Mahler measures. Explicitly, the weighted product of normalized pair distances is at least
$$
 R^{(D^2-\sum_j e_j^2)/2}\prod_g M(g(Rz))^{-e(g)(D-e(g))}.
$$
Every M(g(Rz))≥R^{deg g}, and their product to powers e(g) is ≤M(Q_R) since |m|≥1. Separating e(g)(D−e(g))=e(g)(D−1)−e(g)(e(g)−1), the right side is at least a fixed positive constant times
$$
 x^{-(D-1)κ}R^{(D-1)(D/2-c)+(\sum_j e_j^2-D)/2}.
$$
Consequently
$$
 \sum_j e_j s_j t_j\le (D-1)\bigl(κ+(c-D/2)σ/2\bigr)+O(1/\log x)
 \le (28/3)κ+O(1/\log x).
$$
The last maximum follows by checking (a,b)=(0,10),(0,8),(2,10),(2,8) and the two allowed endpoints of σ. The respective maxima in units of κ are 9, 28/3, 7, 5. In particular for κ=.13 the budget is at most 91/75+o(1).

### 8.3 Global inventory of high-multiplicity root centers

For an integral primitive irreducible g of degree d with g^e|Q let l=D−ed. Since the remaining integral factor has Mahler measure at least R^l after scaling by R, one has M(g(Rz))≪x^{κ/e}R^{(c−l)/e}. Each coefficient g_i is therefore bounded by O(x^{κ/e}R^{(c−l)/e−i}). The last range is at least a fixed positive constant for an occurring factor, since its leading coefficient is a nonzero integer. All other ranges are at least as large. Multiplication bounds the number of g, and therefore their root centers, by x^{G_e} times constants, where for a given box/support one may take
$$
 G_e=\frac{d+1}{e}\bigl(κ+(c-D+ed/2)σ/2\bigr), \qquad d=\lfloor D/e\rfloor.
$$
This dominates smaller d, since κ+(c−D)σ/2≥0 follows from the original nonzero leading coefficient and R≥1. Taking the maximum over all four supports and both σ endpoints gives the following skew-independent exponents Γ_e.

| e | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Γ_e/κ | 4/3 | 1 | 3/5 | 1/3 | 1/3 | 1/3 | 2/9 | 1/5 |

The count is per box. Each g supplies ≤10 centers Re(α)/R since an unscaled root α of g gives scaled root β=α/R. The centers do not depend on which F contains g^e.

### 8.4 Two groups of real windows and exact certificate

Set L_1=L_2=1/5 and L_e=Γ_e+1/250 for e≥3. At κ=.13, max_{e≥3} L_e=13/75+1/250<.17734. Also max_{e≥3} e L_e≤.54. Every source has some root with t_j≥L_{e_j}. Indeed, suppose all t_j<L_{e_j}. Use
$$
 3\sum e_jt_j-\sum e_js_jt_j\le\sum_{s_j<3}(3-s_j)e_jt_j.
$$
If e_1≥3 the right side is at most 3(.54)=1.62. If e_1=2 it is at most 3(.4)+.54=1.74. If e_1=1 it is at most .6+max(2(.54),.8,.4+.54)=1.68, by considering whether the second multiplicity is ≥3, 2 or 1. These same upper bounds apply with fewer roots. It follows that Σe_js_jt_j≥1.26−O(1/log x), strictly larger than 91/75+O(1/log x), contradiction. No simultaneous integer optimization over ordered root patterns is needed.

A root satisfying a positive threshold has bounded |β_j| (because y is bounded), so |y−Re β_j|≪x^{-L_{e_j}}. For e≤2 the O(1) roots per F yield O(1) relative source windows of exponent .2. Sum the known-F §3 graph determinant over the O(M) original distinct factors, giving x^{m0+p_3(.2,ψ)+ε}. For e≥3 the box-wide root center inventory is O(x^{Γ_e}). Each window hits O(1+M x^{-L_e}) original coarse intervals. The baseline graph method on each original interval (independent prime scale) gives x^{p_3(m0,ψ)+ε}, including all its sources. Thus if m0≥13/75+1/250 with fixed margin, total exponent for high roots is at most
$$
 m_0+p_3(m_0,ψ)-1/250+ε\le333/1400-1/250+ε.
$$
This proves the all-curve bound with no condition on the root multiplicities, no shape assumption on the cofactor vector, and no uniform Mordell/Thue input beyond what the original baseline graph treatment already uses.

## 9. Two missing powers improve the catalogues at e=3 and 4

The bounds of §8.3 permit the stronger Γ3=κ and Γ4=3κ/4. At e=3 only the dense case D=10,d=3 formerly exceeded κ. There Q=g³L with cubic g and linear L, each with nonzero leading and constant coefficients. Write g=g0+g1w+g2w²+g3w³ and L=L0+L1w. The missing degrees one and nine imply 3g1L0+g0L1=0 and g3L0+3g2L1=0, respectively. Hence g1g2=g0g3/9≠0. The endpoint divisibilities g0³|c00 and g3³|c22 give |g0g3|≤x^{2κ/3} (skew cancels). The number of endpoint pairs, via one divisor sum, is O(x^{2κ/3+ε}); for each the number of possible nonzero integer pairs g1,g2 is O(x^ε). Only g, not L, is required for a root center. The remaining d≤2 cases give Γ3≤κ by §8.3.

For e=4, the previous bound can exceed 3κ/4 only at D=8,d=2. Then Q=m g^4 with quadratic g, m a nonzero integer. If a=0,b=8 the coefficient of w in Q vanishes, so g1=0 by nonzero constant term. If a=2,b=10 the coefficient of w^7 in Q vanishes, and the nonzero leading coefficient again gives g1=0. Both remaining coefficients g0,g2 are controlled by the endpoint fourth-power divisibilities. Their product is at most x^{κ/2} R^{(2c−8)/4}; equivalently its exponent is κ/2+(c−4)σ/4. Thus there are O(x^{2κ/3+ε}) such g, since c≤5 and σ≤2κ/3. All other e=4 cases in the table cost at most 3κ/4. The refinements depend on exact present/absent coefficients and survive unknown nonzero content m.

### 9.1 Certificate at κ=7/50

With the improved catalogue, take L_1=L_2=.2 and L_e=Γ_e+.004 for e≥3. At κ=.14, all high weights eL_e≤.44, all L_e≤.144. Replacing .54 by .44 in §8.4 bounds the lost mass by at most 1.64; hence the pair budget is at least 1.36−o(1), strictly larger than 28κ/3≈1.30667. The same two counting conclusions hold, with only the lower cutoff m0>.144 (with margin). Use the true height cutoff rather than .14 in the source support argument if needed. In the band .386≤ψ≤.405 with θ=.23557, K(ψ)=7−4ψ+7m0−28θ decreases from .13977475. The difference 1/3−ψ/2−K(ψ) is increasing, with minimum .00055858 at the left. Thus any inherited rank-eight F with H_A(F)≪x^K satisfies the support premise 1/2−3ψ/4>3 log_x(H_A(F))/2 with uniform margin. The full cluster estimates then use .14 as a common upper bound on the coefficient height; the cofactor's fixed implied constant is absorbed by the strict margin. No additional external input is needed for this version. The unenhanced baseline left and right boundary costs are .2355619554 and .2350653460, respectively.

### 9.2 Certificate at κ=3/20 on the same four support patterns

The same refined table works for κ=.15. Set L_1=L_2=.19 and L_e=Γ_e+.004 otherwise. Every e≥3 has eL_e≤.47. If the first root multiplicity is ≥3, the weighted pair budget is at least 3−3(.47)=1.59−o(1). If the first multiplicity is 1, the lost mass is at most .57+max(2(.47),.76,.38+.47)=1.51, so the budget is at least 1.49−o(1). If the first multiplicity is 2 and the second is ≤2 (or absent), the budget is at least 3−3(.38)−.38=1.48−o(1). If the first multiplicity is 2 and the second is ≥3, their combined mass is ≤.38+.47=.85, hence other roots contribute at least .15−o(1) mass and have s_j≥5. Retaining their negative terms in the right side for 3Σe_jt_j−Σe_js_jt_j improves the lower budget to 3−3(.38)−.47+2(.15)=1.69−o(1). Each case contradicts 28κ/3=1.4. All high L_e≤.154 and the low per-curve exponent is p3(.19,ψ). The separate high-skew source treatment is required whenever the original divisibilities do not exclude b≤7 at this larger height.

## 10. A fixed mixed fibre and an unconditional averaged skew bound

In either orientation write d³v²−b³u²=ε with ε=±1, so that K=Q(√(ε d)) is quadratic except d=1, ε=1. In the quadratic case use its maximal order and put β=1+dv√(ε d). Then Tr β=2 and Nβ=−ε b³u². Every ideal prime outside 2u has valuation in (β) divisible by 3. Indeed (β)+(β̄) divides the ideal generated by 2, and (β)(β̄)=(b³u²). Therefore uniquely (β)=C J³, with integral J and with valuations of C in {0,1,2} supported above rational primes dividing 2u. At most 9^{ω(2u)} choices for C suffice (at most two prime ideals above each rational prime). For polynomially bounded variables this is O_ε(x^ε).

For each C, the class [J]^{-1} is a cube root of [C], giving at most |Cl(K)[3]| possibilities. Choose once per class an integral representing ideal I with D0=N(I)≪sqrt(|Disc K|)≪sqrt(d), by the standard Minkowski ideal-class bound. Then JI=(γ) with γ integral, and C I^{-3}=(η) is principal with D0³η integral: D0 belongs to I since its norm annihilates the additive quotient of the integer ring by I. Thus β=η γ³ times a unit. Choose representatives of the unit group modulo cubes, of absolutely bounded size for quadratic fields by the unit theorem (including the finite torsion in the two exceptional imaginary quadratic fields). Absorb the unit cube in γ.

For a fixed unit representative ξ, the trace equation is a binary cubic form at the integer level 2D0³:
$$
  \operatorname{Tr}(D_0^3η ξ γ^3)=2D_0^3 .
$$
In any integral basis for γ its coefficients are integers. After the invertible base change to the two embeddings the form is the sum of two nonzero multiples of independent cubes, so it is separable, even for reducible cubics. A unimodular change to put a primitive direction with nonzero value in the first basis position ensures its affine degree is three (one of directions (1,j), 0≤j≤3 suffices). The coordinate gcd z of any solution satisfies z³|2D0³, hence O(x^ε) labels. Divide by the content of the binary form; for each z the resulting nonzero primitive signed level divides 2D0³. Stewart's coefficient-uniform primitive cubic estimate from baseline §9.3 bounds the solutions by O(x^ε) altogether. No size bound on the generator η or on the representative ξ is needed. Each such γ fixes β and hence v and b for given d,u. In the split exceptional case use O=Z×Z, β=(1+v,1−v). The same ideal factorisation is ordinary coordinatewise factorisation, the class group is trivial, all ideals principal, and the unit group modulo cubes is trivial. The two independent components give the same separable binary cubic and level 2. Both β entries are nonzero for an actual source in this case.

Consequently the number for fixed d,u is O_ε(x^ε |Cl(Q(√(εd)))[3]|), interpreting the factor as one for the split case. Counting *all* d,u of the oriented dyadic box removes any curve or residue-class selection. Distinct positive squarefree d yield distinct quadratic fields of the fixed sign, discriminants at most 8E when d≤2E. The unweighted quadratic class group average of Davenport–Heilbronn gives sum O(1+E) of their 3-torsion orders. A primary proof is Bhargava–Shankar–Tsimerman, *On the Davenport–Heilbronn theorems and second order terms*, Theorem 4, pp. 1–2, https://arxiv.org/pdf/1005.0672; their Theorem 2 states the original asymptotic at both signs. This is an average over all quadratic fields in the denominator range. There are O(1+U) first multiplier values. The dyadic lower constants of a nonempty box allow (1+E)(1+U)≪EU. Thus, orient σ≥0 by reversal,
$$
  \#\{\text{sources in box}\}\ll_ε x^{1/2-ψ/4-5|σ|/4+ε} .
$$
This independent estimate uses no auxiliary-curve or rank hypothesis. If an actual b≤7 top support survives the source divisibility from §8.1 at height κ, then σ≥2−3ψ−4κ+O(1/log x). Its whole box is consequently paid at exponent 5κ+7ψ/2−2+ε. Alternatively counting all correction ideal classes by the Minkowski representative gives O(d^{1/2+ε}) in the fixed fibre by the bound on the number of integral ideals of norm ≤O(sqrt d); this gives the weaker all-box rate x^{1/2−3|σ|/2+ε} without the external quadratic class group average.

## 11. A finite exact cluster certificate at κ=.179

This refinement again concerns the four support patterns of §8.1. The fixed mixed-fibre estimate of §10 pays the other patterns in the stated band. The sole input not used in §§8–9 is the degree and height of an individual rational or quadratic irreducible factor of Q, together with its conjugates. Choose the shared-window saving η=.003 and low-multiplicity width exponent λ=.19. Each usable catalogue of size x^{G+ε} gives that root a threshold G+η; small ε and fixed dyadic constants are absorbed at the final stage.

### 11.1 Pair budget and greedy certificate

Let m=min e_j. In §8.2 use e(D−e)=e(D−m)−e(e−m), with the second factor nonnegative. This bounds the ordered pair budget by (D−m)κ plus (σ/2) times
$$
 (D-m)(c-D)+(D^2-\sum e_j^2)/2 .
$$
This is obtained by the same leading coefficient and Mahler factorization as §8.2. Maximizing the affine expression over 0≤σ≤2κ/(b−5) gives the rational number B in the certificate. As before, the true budget is at most B+O(1/log x).

Given any ordered multiplicity composition E of D, provisional caps u_j for its t_j and the nonincreasing order t_j, the cost-minimizing way to assign mass 1 is to use the capacities e_j min_{i≤j}u_i in index order, filling each until the total reaches 1. Indeed per-unit costs s_j strictly increase. This greedy vector respects the decreasing t_j because the final occupied cap may be only partially used. It lower bounds Σe_j s_j t_j for every feasible source in that cap pattern. If summed capacity is strictly below 1 there is no source for large x. The O(1/log x) deviation in source mass loses at most O(1/log x) cost; there are only finitely many fixed rational capacity patterns.

### 11.2 Available caps and all exceptional labels

Unless a cheaper catalogue applies, roots of e≤2 use the known-F window .19. If the ordered pattern has a single occurrence of e=2, that root is rational and its center catalogue has exponent at most κ by §8.3 with d=1, since b≥8.

At e=3, the cheap rate is 2κ/3 when d=1 or when there are three distinct triple roots. In the latter case their product H over all irreducible factors is cubic defined over the rationals, can be chosen primitive integral, and Q=H³L with L linear and D=10. Section 9's missing first and ninth coefficient argument still gives the 2κ/3 bound for all roots of H: its proof did not require H irreducible. If there are exactly two triple roots, a quadratic g can instead give two conjugates of catalogue rate κ. At e=4, the cheap rate is κ/2 for a rational root. The alternative is one quadratic g with conjugate roots and rate at most 3κ/4 from §9. At e=5, a quadratic g forces D=10 and Q is a constant times g^5; the missing first coefficient forces the middle coefficient of g to vanish. The endpoints then give 2κ/5. A linear factor already has that rate. At e≥6 use the previous ordinary table. The universal cheap multipliers for e=3,...,10 are consequently (2/3,1/2,2/5,1/3,1/3,1/3,2/9,1/5).

At most one exceptional quadratic g with e=3 or 4 can occur, since two such factors would consume degree at least 12. At most one of its conjugates can really need a threshold larger than the cheap threshold. For a triple-root quadratic, b≥8 and the leading coefficient g_2 has |g_2|³≤x^κR^{5−b}. Thus its normalized root gap satisfies
$$
 |β_1-β_2|\ge (R|g_2|)^{-1}\ge x^{-κ/3}R^{(b-8)/3}\ge x^{-κ/3}
$$
by its nonzero integral quadratic discriminant. For quadruple-root quadratics with b=10 the analogous gap is ≥x^{−κ/4}, and for b=8 the quadratic is even, so if one root approaches the compact positive y-range the other is a bounded positive distance away. A root whose t exceeds the cheap threshold is within O(x^{-threshold}) in ordinary distance; hence the mate cannot also exceed that cheap threshold. This is a dichotomy: if neither t exceeds the cheap bound, no quadratic exception is needed at all (it is a numerical input to the contradiction, and no cheap catalogue of generic quadratic factors is asserted). Otherwise mark the one exceeding the cheap bound as the exception; it genuinely has the expensive quadratic catalogue. When D=10 and this marked root has e=3, the other occurrence of e=3 is its mate and has t≤κ/3+η for large x by the same separation.

Finally take D=10, a single rational double root of primitive linear factor L, and a marked quadratic triple-root factor g. With N_L=M(L(Rz))/R and N_g=M(g(Rz))/R², the divisibility L²g³|Q gives N_L²N_g³≪x^κR^{-5}. The respective numbers of coefficient vectors up to these Mahler sizes are ≪N_L²R and ≪N_g³R³, by multiplying the linear and quadratic coefficient ranges. Their product is ≪x^κR^{-1}≤x^κ. Therefore at least one of the two factors belongs to a catalogue of rate κ/2+ε, independent of its companion (the single-factor bound is obtained by inserting U≤C x^{κ/2} into its own coefficient bound; alternatively dyadically stratify). For the contradiction, assign the smaller threshold κ/2+η to that factor. Test both possible assignments. If the cheap factor is g, it is harmless that its marked root also satisfies the definition using the preceding 2κ/3 threshold: such a case cannot remain uncovered, and over-testing only weakens the certificate. The small fixed η permits the ε loss from divisor sums and coefficient constants.

The script small_height_cluster_refined.py makes exactly these choices: zero or one marked slot, the two cheap-factor assignments where applicable, and the D=10 conjugate cap where applicable. Its rational arithmetic for κ=.18, λ=.19, η=.003 finds the least positive difference between minimum greedy pair cost and B to be 13/1000. In particular the same strict exclusion holds at κ=.179. Slot caps arising solely from separation are used only in the contradiction; hitting a prescribed catalogue threshold always refers to a root for which the corresponding actual inventory has been proved. Thus every actual source is in either an ordinary .19 per-F window or one of the indicated box-shared center windows. No per-factor dependence on an implicitly chosen dyadic Mahler size leaks into the count.

### 11.3 Numerical integration with strict margins

A robust target is θ=.234895 on .3821≤ψ≤.406. At L=.3821, the old b(L)=.23489313060…, K(L)=.17894765688…<.179 and the worst bad-top skew exponent 5K+7ψ/2−2=.23208828438…<θ. Both K and the last expression decrease over this band. At R=.406 the old b(R)=.23450445536…<θ. For ψ≤.388 the coarse m0≥.182457>.179+.003, so every shared window costs at most b(ψ)−.003≤.234857143. For ψ≥.388, K≤.148139 and use κ=.15, so every shared width exponent≤.153<m0. Across the band the ordinary .19 neighborhoods cost at most m0+p3(.19,ψ)≤.183487+.050358<θ by W≤6.4. The lower support exclusion a≤2 still holds with κ=.179 because 1/2−3ψ/4>κ throughout the band. The exceptional top b≤7 is paid by §10 as above, with its *actual* height K plus arbitrarily small slack. The strict margins allow coarse production and the polynomial-height inequalities to be perturbed separately.
